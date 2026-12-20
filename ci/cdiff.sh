#!/usr/bin/env bash
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/.." && pwd)
[ -n "${HPL_NIX_ENV:-}" ] || exec nix develop "$root" -c "$0" "$@"
usage() { echo "usage: ci/cdiff.sh REV [-j N] [--tokens] [--full] [--base-only] [--seeds A..B] [--tree DIR] [--out DIR] [--emitted DIR]" >&2; exit 2; }
rev=${1:-}; [ -n "$rev" ] || usage; shift
tokens=0; seeds=${CDIFF_SEEDS:-201..350}; tree=$root; out=; emitted=; baseonly=0; J=4
while [ $# -gt 0 ]; do case $1 in
  -j) J=${2:?}; shift ;; --tokens) tokens=1 ;; --base-only) baseonly=1 ;; --full) export CGEN_MODE=full ;; --seeds) seeds=${2:?}; shift ;; --tree) tree=$(realpath "${2:?}"); shift ;; --out) out=$(realpath -m "${2:?}"); shift ;; --emitted) emitted=$(realpath -e "${2:?}"); shift ;; *) usage ;; esac; shift; done
croot=${CDIFF_CACHE:-$HOME/.cache/hpl-cdiff}; gen=${CGEN_MODE:-emit}; t_start=$(date +%s)
last=$(cat "$croot/last-wall-$gen" 2> /dev/null || echo unknown)
echo "cdiff: expected duration $([ "$last" = unknown ] && echo unknown || echo "about $((last / 60)) min ($last s, the last $gen run)"). Narrower first: for a change inside one pass, leaner FILE.lean -T oracle -Z dump=NAME prints a function's IR after every stage in seconds; lake test -- NAME runs the tests that reach the pass." >&2
sha=$(git -C "$root" rev-parse --verify "$rev^{commit}") || { echo "cdiff: unknown revision $rev" >&2; exit 2; }
cache=$croot/$sha; mkdir -p "$cache"; touch "$cache"
s0=${seeds%%..*}; s1=${seeds##*..}; wt=$cache/tree
covering() {
  local d r
  for d in "$cache"/c-*; do
    [ -e "$d/.done" ] || continue
    r=${d##*/c-}
    [ "${r%%..*}" -le "$s0" ] && [ "${r##*..}" -ge "$s1" ] && { echo "$d"; return; }
  done
}
exec 9> "$cache/lock"
if command -v flock > /dev/null; then
  flock -n 9 || { echo "cdiff: another run is making the base of ${sha:0:10}; waiting for it" >&2; flock 9; }
fi
base=$(covering)
if [ -z "$base" ]; then
  base=$cache/c-$seeds
  [ -d "$wt" ] || git -C "$root" worktree add -q --detach "$wt" "$sha" >&2 || { echo "cdiff: cannot create the worktree for $sha" >&2; exit 2; }
  "$here/cgen.sh" -j "$J" "$wt" "$base" "$seeds" >&2 || { echo "cdiff: cgen failed at $sha" >&2; exit 2; }
  touch "$base/.done"
  [ -n "${CDIFF_KEEP_TREE:-}" ] || git -C "$root" worktree remove --force "$wt" >&2 || true
fi
ls -1dt "$croot"/*/ 2> /dev/null | tail -n +$(( ${CDIFF_KEEP:-6} + 1 )) | while read -r old; do
  old=${old%/}
  [ "$old" != "$cache" ] || continue
  ( exec 9> "$old/lock" && flock -n 9 || exit 0
    [ -n "$(find "$old" -maxdepth 0 -mmin +120)" ] || exit 0
    [ ! -d "$old/tree" ] || git -C "$root" worktree remove --force "$old/tree"
    rm -rf -- "$old" ) 2> /dev/null
done
git -C "$root" worktree prune
flock -u 9 2> /dev/null
if [ $baseonly = 1 ]; then echo "cdiff base=${sha:0:10} ready in $base"; exit 0; fi
if [ -n "$out" ]; then mkdir -p "$out"; else out=$(mktemp -d "${TMPDIR:-/tmp}/cdiff.XXXXXX"); fi
[ -n "$emitted" ] || { emitted=$out/c; "$here/cgen.sh" -j "$J" "$tree" "$emitted" "$seeds" >&2 || { echo "cdiff: cgen failed at $tree" >&2; exit 2; }; }
hashprog='
  for my $f (@ARGV) {
    my $s;
    if ($ENV{CDIFF_TOKENS}) {
      open my $p, "-|", $ENV{CDIFF_CC}, "-E", "-P", $f or die "cc: $!";
      local $/; $s = <$p>; close $p;
      if ($?) { print "$f\tPPFAIL\n"; next }
      $s = join "\n", $s =~ /"(?:\\.|[^"\\])*"|\x27(?:\\.|[^\x27\\])*\x27|\w+|\S/g;
    } else {
      open my $h, "<", $f or die; local $/; $s = <$h>;
    }
    $s =~ s/\Q$ENV{CDIFF_STRIP}\E/TREE/g;
    print "$f\t", sha256_hex($s), "\n";
  }'
gmode() { cut -d' ' -f1 "$1/mode" 2> /dev/null || echo full; }
mixed=0; [ "$(gmode "$base")" = "$(gmode "$emitted")" ] || mixed=1
mani() {
  export CDIFF_STRIP=$2
  ( cd "$1" && find compile corpus fuzz -type f -name '*.c' | LC_ALL=C sort | xargs -d '\n' -P "$J" -n 40 perl -MDigest::SHA=sha256_hex -e "$hashprog"
    cat failures.txt 2> /dev/null | sed 's/^/FAIL\//; s/ rc=.*//; s/$/\t-/'
    [ $mixed = 1 ] || sed 's/^/FAIL\/compile-test\//; s/$/\t-/' compile.failed-tests 2> /dev/null
    sed 's/ .*//; s/^/FAIL\/gen\//; s/$/\t-/' fuzz-gen.failed 2> /dev/null ) | LC_ALL=C sort -t "$(printf '\t')" -k1,1
}
export CDIFF_TOKENS=$tokens
if [ $tokens = 1 ]; then CDIFF_CC=$(cd "$tree" && lake query leanercc)/bin/leaner-cc; export CDIFF_CC; [ -x "$CDIFF_CC" ] || { echo "cdiff: --tokens needs leaner-cc" >&2; exit 2; }; fi
mani "$base" "$wt" | awk -F'\t' -v a="$s0" -v b="$s1" '
  $1 ~ /^(fuzz\/|FAIL\/fuzz\/|FAIL\/gen\/)gen-[0-9]+/ { n = $1; sub(/^[A-Za-z\/]*gen-/, "", n); sub(/[^0-9].*$/, "", n); if (n + 0 < a || n + 0 > b) next }
  { print }' > "$out/base.manifest"; mani "$emitted" "$tree" > "$out/new.manifest"
LC_ALL=C join -t "$(printf '\t')" -a1 -a2 -e MISSING -o 0,1.2,2.2 "$out/base.manifest" "$out/new.manifest" > "$out/joined.tsv"
same=$(awk -F'\t' '$2 == $3' "$out/joined.tsv" | wc -l)
awk -F'\t' '$2 != $3 && $2 != "MISSING" && $3 != "MISSING" {print "changed\t" $1}' "$out/joined.tsv" > "$out/changed.txt"
awk -F'\t' '$2 == "MISSING" {print "missing-in-baseline\t" $1} $3 == "MISSING" {print "missing-in-head\t" $1}' "$out/joined.tsv" > "$out/missing.txt"
changed=$(wc -l < "$out/changed.txt"); missing=$(wc -l < "$out/missing.txt")
echo "cdiff base=${sha:0:10} mode=$([ $tokens = 1 ] && echo tokens || echo bytes) gen=$(gmode "$base")/$(gmode "$emitted") seeds=$seeds same=$same changed=$changed missing=$missing out=$out"
cat "$out/changed.txt" "$out/missing.txt"
[ $mixed = 0 ] || for d in "$base" "$emitted"; do echo "compile-test failures not compared (generators differ): $(gmode "$d") $(wc -l < "$d/compile.failed-tests" 2> /dev/null || echo 0)"; done
mkdir -p "$croot" && echo $(( $(date +%s) - t_start )) > "$croot/last-wall-$gen"
[ "$changed" = 0 ] && [ "$missing" = 0 ]
