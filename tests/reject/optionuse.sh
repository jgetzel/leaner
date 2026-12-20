#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build leaner >&2
H=$PWD/.lake/build/bin/leaner; T=$PWD/.lake/test/optionuse; rm -rf "$T"; mkdir -p "$T"
export LEAN_PATH="$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
F=tests/corpus/lean/Tokenizer.lean
n=0
refuses() {
  local want=$1; shift
  if "$@" > "$T/out" 2> "$T/err"; then echo "FAIL: optionuse: accepted: $*" >&2; exit 1; fi
  grep -qF -- "$want" "$T/err" || { cat "$T/err" >&2; echo "FAIL: optionuse: $*: the error lacks: $want" >&2; exit 1; }
  n=$((n + 1))
}
accepts() { "$@" > /dev/null 2> "$T/err" || { cat "$T/err" >&2; echo "FAIL: optionuse: refused: $*" >&2; exit 1; }; }
refuses "no such option" "$H" $F -o "$T/o.c" --alll
refuses "no such option" "$H" $F -o "$T/o.c" -Z typo
refuses "no pass" "$H" $F -o "$T/o.c" -Z disable=typo
refuses "has no effect: it needs --setup" "$H" $F -o "$T/o.c" --dep-hash 1
refuses "-O0 and -O1 together" "$H" $F -o "$T/o.c" -O0 -O1
refuses "has no effect: the layout is Lean's" "$H" $F -o "$T/o.c" -Z no-unbox -Z soa=all
accepts "$H" $F -o "$T/o.c" -Z soa=all
refuses "has no effect: the layout is Lean's" "$H" $F -o "$T/o.c" -Z no-unbox -Z allow-boxed
accepts "$H" $F -o "$T/o.c" -O0 --hpli "$T/hpli"
accepts "$H" $F -o "$T/o.c" -Z no-unbox --hpli "$T/hpli"
accepts "$H" $F -o "$T/o.c" --hpli "$T/hpli"
refuses "has no effect: it is not used with --explain" "$H" $F -o "$T/o.c" --explain --pass-cache "$T/pc"
accepts "$H" $F -o "$T/o.c" --pass-cache "$T/pc"
refuses "has no effect: nothing is cloned" "$H" $F -o "$T/o.c" -Z disable=clone -Z clone-depth=2
refuses "has no effect: nothing is cloned" "$H" $F -o "$T/o.c" -O0 -Z disable=clone -Z clone-threshold=5
accepts "$H" $F -o "$T/o.c" --runtime lean -O0 -Z clone-depth=2
accepts "$H" $F -o "$T/o.c" --runtime lean -Z clone-depth=2
refuses "has no effect: it needs --pass-cache" "$H" $F -o "$T/o.c" -T pass-cache-check
refuses "has no effect: -Z store=off" "$H" $F -o "$T/o.c" -Z store=off -T store-check
refuses "is a setting of --runtime leaner" "$H" $F -o "$T/o.c" --runtime lean --allocator leaner
refuses "no function of the module ends with it" "$H" $F -T oracle -Z dump=nosuchfunction
refuses "--only=nosuchfunction: no function of the module ends with it" "$H" $F -T oracle --only nosuchfunction
accepts "$H" $F -T oracle -T no-roots
lake_refuses() {
  local want=$1; shift
  if lake "$@" > "$T/out" 2>&1; then echo "FAIL: optionuse: lake accepted: $*" >&2; exit 1; fi
  grep -qF -- "$want" "$T/out" || { cat "$T/out" >&2; echo "FAIL: optionuse: lake $*: the error lacks: $want" >&2; exit 1; }
  n=$((n + 1))
}
lake_refuses "hpl's lakefile reads no such key" build hpl -Ktypo=1
lake_refuses "Lake applies -K only together with -R" build hpl -Kbuild=dev
echo "ok: optionuse: $n typos and inapplicable options of hpl and lake -K fail with a message naming the option and why"
