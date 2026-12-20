#!/usr/bin/env bash
set -euo pipefail
usage() { echo "usage: ci-bisect.sh [-j N] here|stage STAGE COMMIT | GOOD BAD STAGE" >&2; exit 2; }
J=
[ "${1:-}" != -j ] || { J=${2:?ci-bisect: -j needs a number}; shift 2; }
JV=$J; [ -z "${CI_ON:-}" ] || JV='{cores}'
JF=${JV:+-j $JV}
[ $# = 3 ] || usage
G=$(git rev-parse --path-format=absolute --git-common-dir)
WT=${CI_WT:-$G/swarm/ci-wt}; LOGS=$WT.logs; mkdir -p "$LOGS"
if [ "$1" = here ]; then D=$PWD; else D=$WT
  exec 9> "$WT.lock"; flock -n 9 || { echo "ci-bisect: $WT is in use by another ci-bisect.sh (lock $WT.lock); wait for it or set CI_WT to another path" >&2; exit 2; }
  [ -e "$WT/.git" ] || git worktree add -q --detach "$WT" HEAD
fi
SEC=; CAP=
failed() { sed -n 's/^test=\([^ ]*\) result=FAIL .*/\1/p' "$1" 2> /dev/null | tr '\n' ' ' | sed 's/ $//'; }
absent() { local c=$1 n o=; shift; for n; do git cat-file -e "$c:tests/$n.lean" 2> /dev/null || o+=" $n"; done; echo "${o# }"; }
CI_PROFILE=${CI_STATE:-$HOME/.cache/hpl-ci}/devshell; mkdir -p "$(dirname "$CI_PROFILE")"
NIX="nix develop --profile $CI_PROFILE . -c"

superseded() {
  [ -n "${CI_TIP:-}" ] || return 1
  local b=${CI_TIP%%:*} t tip; t=$(git rev-parse "${CI_TIP#*:}^{commit}")
  git fetch -q origin "+refs/heads/$b:refs/remotes/origin/$b" 2> /dev/null || return 1
  tip=$(git rev-parse -q --verify "refs/remotes/origin/$b") || return 1
  [ "$tip" != "$t" ] && git merge-base --is-ancestor "$t" "$tip"
}
SUPER=
super_line() { SUPER=1; echo "bisect stage=$st good=$(git rev-parse --short=10 "$good") bad=$(git rev-parse --short=10 "$bad") batch=${#cs[@]} steps=${1:-0} result=superseded tip=$(git rev-parse --short=10 "refs/remotes/origin/${CI_TIP%%:*}")"; }

stage() {
  local cmd c log rc=0 s=$SECONDS note= rows= sec= pre= ab why= targs= p
  case $1 in build) cmd='lake build leaner';; run) cmd='lake test';; smoke) cmd="ci/smoke.sh $JF";; gate) cmd="${LANG_BENCH:-$HOME/workspace/lang-bench}/tools/hpl-at.sh . gate.sh";;
    *) echo "ci-bisect: unknown stage '$1'; stages: build run smoke gate" >&2; exit 2;; esac
  [ -z "${CI_TEST_CMD:-}" ] || { cmd=$CI_TEST_CMD; NIX=; }
  [ "$1" != run ] || [ -n "${CI_TEST_CMD:-}" ] || targs=${JF:+$JF }${CI_TEST_ARGS:-}
  c=$(git rev-parse --short=10 "$2^{commit}"); log=$LOGS/$1-$c.log
  [ "$D" != "$WT" ] || { git -C "$WT" reset -q --hard && git -C "$WT" clean -qfdx -e .lake -e target && git -C "$WT" checkout -q --detach "$c"; } || { echo "ci-bisect: cannot check out $c in $WT" >&2; return 9; }
  if [ "$1" = run ] && [ -n "$SEC" ]; then
    sec=${SEC// /,}; log=$LOGS/run.$(tr / _ <<< "${sec:0:80}")-$c.log
    if [ -n "$(absent "$c" $SEC)" ]; then echo "stage stage=$1 commit=$c result=absent secs=0 on=${CI_ON:-here} note=section-absent section=$sec log=-"; return 0; fi
    targs="${targs:+$targs }$SEC"
  fi
  [ -z "$targs" ] || cmd="$cmd -- $targs"
  [ -z "$sec" ] || [ -z "${CAP:-}" ] || cmd="timeout -k 10 $CAP $cmd"
  ( cd "$D"
    export GATE_COMMIT=$c GATE_ANCESTORS="$(git rev-list --abbrev-commit --abbrev=10 HEAD | tr '\n' ' ')"
    if [ -n "${CI_ON:-}" ]; then "${CLAIM:-$HOME/.local/bin/claim}" offload --on "$CI_ON" --who "${CI_WHO:-hpl-ci}" ${J:+--cores "$J"} --mem "${CI_MEM:-16}" -- env GATE_COMMIT="$GATE_COMMIT" GATE_ANCESTORS="$GATE_ANCESTORS" $cmd
    else $NIX $cmd; fi ) > "$log" 2>&1 || rc=$?
  if [ "$1" = gate ] && [ $rc = 1 ] && [[ $(tail -n 1 "$log") == 'gate: FAIL;'* ]] &&
    rows=$(sed -nE 's/^gate bench=([^ ]+) status=REGRESSED[A-Z_]*( .*)?$/\1/p' "$log") && [ -n "$rows" ]; then
    note=$(grep -vxF "$(tr ' ' '\n' <<< "${CI_GATE_KNOWN:-comm_csv}")" <<< "$rows" | tr '\n' ',' || true)
    if [ -n "$note" ]; then rc=3; else rc=0; note=known-red-only; fi
  elif [ $rc = 124 ] && [ -n "${CAP:-}" ]; then rc=5; why=over-cap-${CAP}s
  elif [ $rc != 0 ]; then rc=1; fi
  echo "stage stage=$1 commit=$c result=$(case $rc in 0) echo ok;; 3) echo regression;; 5) echo skip;; *) echo failed;; esac) secs=$((SECONDS - s)) on=${CI_ON:-here}${why:+ note=$why}${note:+ rows=${note%,}}${sec:+ section=$sec} log=$log"
  return $rc
}

case $1 in
stage|here) stage "$2" "$3";;
*)
  good=$(git rev-parse "$1^{commit}"); bad=$(git rev-parse "$2^{commit}"); st=$3
  git merge-base --is-ancestor "$good" "$bad" || { echo "ci-bisect: $1 is not an ancestor of $2; give the last green commit and a later red one" >&2; exit 2; }
  mapfile -t cs < <(git rev-list --reverse --first-parent "$good..$bad")
  [ ${#cs[@]} -gt 0 ] || { echo "ci-bisect: no commits between $1 and $2" >&2; exit 2; }
  SECS=
  if superseded; then super_line; exit 0; fi
  if [ "$st" = run ] && [ -z "${CI_ON:-}" ] && SEC=$(failed "$LOGS/run-$(git rev-parse --short=10 "$bad").log") && [ -n "$SEC" ]; then
    rc=0; rec=$(stage run "$bad") || rc=$?
    if [ $rc = 0 ]; then SEC=; else
      SECS=$SEC; CAP=$(( $(sed -n 's/.* secs=\([0-9]*\) .*/\1/p' <<< "$rec") * 3 + ${CI_CAP_SLACK:-60} )); [ $CAP -ge 1 ] || CAP=1
    fi
    echo "bisect-check ${rec#stage } cap=${CAP:-none}"
  else SEC=; fi
  bisect1() {
    local lo=-1 hi=$((${#cs[@]} - 1)) steps=0 tried=0 maxt=$((4 * $(awk -v n=${#cs[@]} 'BEGIN{k=0; while (2^k < n) k++; print k}') + 4)) mid d k rec rc c who extra= par ab sk=" "
    while [ $((hi - lo)) -gt 1 ] && [ $tried -lt $maxt ]; do
      if superseded; then super_line $steps; return 0; fi
      mid=$(((lo + hi) / 2)); k=-1
      for d in $(seq 0 $((hi - lo))); do
        for k in $((mid + d)) $((mid - d)); do [ $k -gt $lo ] && [ $k -lt $hi ] && [[ $sk != *" $k "* ]] && break || k=-1; done
        [ $k != -1 ] && break
      done
      [ $k != -1 ] || break
      tried=$((tried + 1)); rc=0; rec=$(stage "$st" "${cs[k]}") || rc=$?
      case $rc in 9) exit 2;; 0) lo=$k; steps=$((steps + 1));; 5) sk="$sk$k "; extra=" skipped=$(wc -w <<< "$sk")";; *) hi=$k; steps=$((steps + 1));; esac
      echo "bisect-step ${rec#stage }"
    done
    c=${cs[hi]}; who=$(git log -1 --format='%(trailers:key=Swarm-Agent,valueonly)' "$c" | head -1)
    [ $((hi - lo)) -le 1 ] || extra="$extra range=$(git rev-parse --short=10 "${cs[lo + 1]}")..$(git rev-parse --short=10 "$c")"
    if [ -n "$SEC" ]; then
      par=$([ $hi = 0 ] && echo "$good" || echo "${cs[hi - 1]}")
      ab=$(absent "$par" $SEC); [ -z "$ab" ] || extra="$extra section-added=$(git rev-parse --short=10 "$c")"
    fi
    echo "bisect stage=$st good=$(git rev-parse --short=10 "$good") bad=$(git rev-parse --short=10 "$bad") batch=${#cs[@]} steps=$steps culprit=$(git rev-parse --short=10 "$c") author=${who:-$(git log -1 --format=%an "$c")}${SEC:+ section=${SEC// /,}}$extra subject=\"$(git log -1 --format=%s "$c" | cut -c1-80)\""
  }
  if [ -n "$SECS" ]; then for SEC in $SECS; do bisect1; [ -z "$SUPER" ] || break; done; else bisect1; fi;;
esac
