#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake -q build hpl LeanerPar >&2
export LEAN_PATH=$PWD/.lake/build/lib/lean
d=.lake/tsan-hpl; mkdir -p "$d"
TS="-fsanitize=thread -g -O1"
leanc -O3 -c .lake/build/ir/LeanerPar.c -o "$d/LeanerPar.o"; leanc $TS -c .lake/build/ir/LeanerPar.c -o "$d/LeanerPar.ts.o"
lean -c "$d/phref.c" tests/run/parallel/hpl/ParHpl.lean; leanc -O2 -c "$d/phref.c" -o "$d/phref.o"; leanc "$d/phref.o" "$d/LeanerPar.o" -o "$d/phref"
lean -c "$d/pnref.c" tests/run/ParNat.lean; leanc -O2 -c "$d/pnref.c" -o "$d/pnref.o"; leanc "$d/pnref.o" "$d/LeanerPar.o" -o "$d/pnref"
lean -c "$d/tkref.c" tests/run/TaskHpl.lean; leanc -O2 -c "$d/tkref.c" -o "$d/tkref.o"; leanc "$d/tkref.o" -o "$d/tkref"
lean -c "$d/tfref.c" tests/run/TaskFiles.lean; leanc -O2 -c "$d/tfref.c" -o "$d/tfref.o"; leanc "$d/tfref.o" -o "$d/tfref"
{ "$d/phref" matmul 128 | cut -d' ' -f1; "$d/phref" map 50000 | cut -d' ' -f1; } > "$d/ParHpl.ref"; "$d/pnref" > "$d/ParNat.ref"; "$d/tkref" | sort > "$d/TaskHpl.ref"
rm -rf "$d/tfdir"; mkdir -p "$d/tfdir"; "$d/tfref" "$d/tfdir" > "$d/TaskFiles.ref"
fail=0
for prog in ParHpl ParNat TaskHpl TaskFiles; do
  case $prog in ParHpl) src=tests/run/parallel/hpl/ParHpl.lean; decls="--decl matmul --decl mapHeavy --decl main -Z allow-rt" ;;
                ParNat) src=tests/run/ParNat.lean; decls="--decl shift --decl main -Z allow-rt" ;;
                TaskHpl) src=tests/run/TaskHpl.lean; decls="" ;;
                TaskFiles) src=tests/run/TaskFiles.lean; decls="-Z allow-rt" ;; esac
  for t in 7 63; do
    .lake/build/bin/leaner $src -o "$d/$prog$t.c" $decls --runtime leaner --allocator platform --threads $t 2> "$d/$prog$t.txt" \
      || { grep -v ': note:' "$d/$prog$t.txt" | head >&2 || true; echo "FAIL: tsan-leaner: hpl refused $prog" >&2; exit 1; }
    for ctl in "" control; do
      b=$d/$prog$t${ctl:+-ctl}
      leanc $TS ${ctl:+-DHPL_TSAN_CONTROL} -c "$d/$prog$t.c" -o "$b.o" 2> /dev/null; leanc $TS "$b.o" "$d/LeanerPar.ts.o" -o "$b"
      if [ $prog = ParHpl ]; then { "$b" matmul 128 | cut -d' ' -f1; "$b" map 50000 | cut -d' ' -f1; } > "$b.out" 2> "$b.err" || true
      elif [ $prog = TaskHpl ]; then "$b" 2> "$b.err" | sort > "$b.out" || true
      elif [ $prog = TaskFiles ]; then rm -rf "$d/tfdir"; mkdir -p "$d/tfdir"; "$b" "$d/tfdir" > "$b.out" 2> "$b.err" || true
      else "$b" > "$b.out" 2> "$b.err" || true; fi
      n=$(grep -c 'WARNING: ThreadSanitizer' "$b.err" || true)
      o=ok; cmp -s "$b.out" "$d/$prog.ref" || o=differs
      echo "tsan $prog threads=$t${ctl:+ control} reports=$n out=$o"
      if [ -z "$ctl" ]; then [ "$n" = 0 ] && [ $o = ok ] || fail=1
      else [ "$n" -ge 1 ] || { echo "FAIL: tsan-leaner: the control of $prog at $t threads was not reported (TSan does not see the workers?)" >&2; fail=1; }; fi
    done
  done
done
[ $fail = 0 ] || { echo "FAIL: tsan-leaner: a report, a differing output or an unreported control (files in $d)" >&2; exit 1; }
echo "ok: tsan-leaner: ParHpl, ParNat, TaskHpl and TaskFiles at --threads 7 and 63 under ThreadSanitizer: no report, output Lean's; each control reported"