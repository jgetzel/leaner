#!/usr/bin/env bash
set -u
cd "$(dirname "$0")/.."
base=${LINT_BASE:-origin/main}
mb=$(git merge-base "$base" HEAD 2>/dev/null || echo "$base")
files=()
if [ $# -gt 0 ]; then
  files=("$@")
else
  while IFS= read -r f; do files+=("$f"); done < <({ git diff --name-only --diff-filter=d "$mb"; git ls-files --others --exclude-standard; } | grep '\.lean$' | sort -u)
fi
mods=()
skipped=()
for f in "${files[@]}"; do
  case "$f" in
    *.lean)
      case "$f" in
        Main.lean|Hpl.lean|Hpl/*|Leaner/*) m=${f%.lean};;
        runtime/*|gear/*|library/*) m=${f#*/}; m=${m%.lean};;
        tests/fuzz/*) m=${f#tests/fuzz/}; m=${m%.lean};;
        tests/Harness*) m=${f#tests/}; m=${m%.lean};;
        *) skipped+=("$f"); continue;;
      esac
      mods+=("${m//\//.}");;
    *) mods+=("$f");;
  esac
done
[ ${#skipped[@]} -gt 0 ] && echo "lint: not library modules, skipped: ${skipped[*]}"
[ ${#mods[@]} -eq 0 ] && { echo "lint: ok: nothing to lint"; exit 0; }
t0=$(date +%s%N)
sc=.lake/source-check/bin/source-check
lake -q -d tools/source-check build > .lake/lint-sc-build.log 2>&1 || { cat .lake/lint-sc-build.log; echo "lint: FAIL: source-check does not build"; exit 1; }
tg=()
for m in "${mods[@]}"; do tg+=("+$m"); done
lake -q --log-level=error build "${tg[@]}" || { echo "lint: FAIL: lake build of the touched modules"; exit 1; }
export LEAN_PATH=$(lake env printenv LEAN_PATH)
o=()
for m in "${mods[@]}"; do o+=(--only "$m"); done
"$sc" warnings "${o[@]}" --changed "$mb" + escapes "${o[@]}" + partials "${o[@]}" + reentry "${o[@]}" + views "${o[@]}" + produced "${o[@]}" + libs "${o[@]}" + layers "${o[@]}" + lock "${o[@]}" --check tests/source-check/statements.lock + envlint "${o[@]}"
rc=$?
echo "lint: ${#mods[@]} modules, $(( ($(date +%s%N) - t0) / 1000000 )) ms, exit $rc"
exit $rc
