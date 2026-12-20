#!/usr/bin/env bash
. "$(dirname "$0")/../Harness/memcap.sh"
set -euo pipefail
cd "$(dirname "$0")/../.."
. tests/Harness/leanc.sh
lake build leaner >&2
T=.lake/test/debug; rm -rf "$T"; mkdir -p "$T"
SRC=tests/run/Debug.lean
H=.lake/build/bin/leaner
$H $SRC -o "$T/plain.c" --decl scaleSum --decl mixLoop
$H $SRC -o "$T/dbg.c" --decl scaleSum --decl mixLoop --debug
LIB=$(lean --print-prefix)/lib/lean
for v in plain dbg; do leanc -O3 -c "$T/$v.c" -o "$T/$v.o"; objdump -d --no-show-raw-insn "$T/$v.o" | sed 1,3d | sed 's/^ *[0-9a-f]*:\t//' > "$T/$v.asm"; done
cmp "$T/plain.asm" "$T/dbg.asm" || { echo "FAIL: --debug changed the machine code" >&2; exit 1; }
leanc -O0 -g -c "$T/dbg.c" -o "$T/dbg0.o"
leanc "$T/dbg0.o" -o "$T/dbg0"
LINE=$(grep -n '^@\[noinline\] def scaleSum' $SRC | cut -d: -f1)
OUT=$(gdb -q -batch -ex "set pagination off" -ex "break $SRC:$LINE" -ex run -ex "print factor" -ex "print n" -ex bt "./$T/dbg0" 2>&1)
echo "$OUT" | grep -q "Breakpoint 1, l_scaleSum (factor=3, n=1000)" || { echo "$OUT" >&2; echo "FAIL: breakpoint at $SRC:$LINE not hit with Lean parameter names" >&2; exit 1; }
echo "$OUT" | grep -q '^\$1 = 3$' || { echo "$OUT" >&2; echo "FAIL: factor not printed" >&2; exit 1; }
grep -q "^/\* hpl-sym l_scaleSum scaleSum tests/run/Debug.lean:$LINE \*/$" "$T/dbg.c" || { echo "FAIL: no hpl-sym record" >&2; exit 1; }
echo "ok: debug: breakpoint $SRC:$LINE hit, factor=3 n=1000 by Lean name; machine code identical with and without --debug"
