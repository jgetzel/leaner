#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")/.." && pwd); d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
fail() { echo "FAIL: ci-test: $*" >&2; exit 1; }
suite() {
  cat > tests/suite.sh <<'EOF'
#!/usr/bin/env bash
set -u
cd "$(dirname "$0")/.."
[ "${1:-}" != -- ] || shift
R=$TRACE.d; rm -rf "$R"; mkdir -p "$R"; rc=0
for f in tests/*.lean; do
  n=$(basename "$f" .lean)
  [ $# = 0 ] || [[ " $* " = *" $n "* ]] || continue
  echo "$n" >> "$TRACE"
  if ( . "$f" ); then echo "test=$n result=ok secs=0"; else echo "test=$n result=FAIL secs=0 why=\"$n\""; rc=1; fi
done
exit $rc
EOF
  chmod +x tests/suite.sh
}
git init -q --bare -b main "$d/origin.git"; git init -q -b main "$d/w"; cd "$d/w"
git config user.name ci-test; git config user.email ci-test@localhost; git remote add origin "$d/origin.git"
mkdir ci; cp "$src"/ci/ci-run.sh "$src"/ci/ci-bisect.sh ci/; git add ci; git commit -qm base
export CI_STATE=$d/state CI_TEST_CMD='test ! -e BAD' HPL_CHECK_CACHE_DIR=$d/check-cache
(
export CI_GATE_KNOWN="known first" CI_TEST_CMD="bash $d/mock"
gate_case() {
  local want=$1 result=$2 rc=0 line
  shift 2
  printf 'echo "%s"\n' "$@" > "$d/mock"
  echo 'exit 1' >> "$d/mock"
  line=$(ci/ci-bisect.sh here gate HEAD) || rc=$?
  [[ $rc = "$want" && $line = *" result=$result "* ]] || fail "gate expected $result ($want), got $line ($rc)"
  if [ "$result" = ok ]; then [[ $line = *" rows=known-red-only "* ]] || fail "$line"; fi
  if [ "$result" = regression ]; then [[ $line = *" rows=new "* ]] || fail "$line"; fi
}
known='gate bench=known status=REGRESSED instructions=42'
done_line='gate: FAIL; fix the regression'
gate_case 1 failed 'error: build failed'
gate_case 1 failed "$done_line"
gate_case 1 failed "$known" 'error: interrupted'
gate_case 0 ok "$known" 'gate bench=first status=REGRESSED_RSS instructions=30' "$done_line"
gate_case 3 regression "$known" 'gate bench=new status=REGRESSED_RSS instructions=40' "$done_line"
)
git push -q origin main; ci/ci-run.sh run > "$d/1.out" || fail "the base commit is not green: $(cat "$d/1.out")"
[ "$(git rev-parse origin/green 2>/dev/null || git ls-remote origin green | cut -f1)" = "$(git rev-parse HEAD)" ] || fail "green was not pushed"
echo a > a; git add a; git commit -qm good1
touch BAD; git add BAD; git commit -qm "bad" -m "Swarm-Agent: culprit-agent"; bad=$(git rev-parse --short=10 HEAD)
echo b > b; git add b; git commit -qm good2; echo c > c; git add c; git commit -qm good3; git push -q origin main
! ci/ci-run.sh run > "$d/2.out" 2> "$d/2.err" || fail "a batch with a failing commit is green"
grep -q "^ci run branch=main .* result=red stage=build culprit=- batch=4 .* range=$(git rev-parse --short=10 origin/green)\.\.$(git rev-parse --short=10 HEAD) " "$d/2.out" || fail "red run does not report the range: $(cat "$d/2.out")"
! grep -q '^bisect' "$d/2.err" "$d/2.out" || fail "red run bisected"
grep -q ' cache=off$' "$d/1.out" || fail "the first run (no uncached run recorded) is not uncached: $(cat "$d/1.out")"
git rm -q BAD; echo a2 > a; git commit -qam "fix and code"; git push -q origin main
ci/ci-run.sh run > "$d/11.out" || fail "fix batch: $(cat "$d/11.out")"
grep -q '^stage stage=build .* result=ok' "$d/11.out" && grep -q ' cache=on$' "$d/11.out" || fail "a batch with a code file ran cached wrongly: $(cat "$d/11.out")"
echo b2 > b; git commit -qam code2; git push -q origin main
CI_UNCACHED_EVERY=0 ci/ci-run.sh run > "$d/12.out" && grep -q ' cache=off$' "$d/12.out" || fail "CI_UNCACHED_EVERY=0: not uncached: $(cat "$d/12.out")"

export CI_TEST_CMD=tests/suite.sh TRACE=$d/trace
mkdir tests; suite
echo '[ ! -e BAD3 ] || touch "$R/a"' > tests/A.lean; echo '[ ! -e BAD2 ]' > tests/B.lean; echo '[ ! -e "$R/a" ]' > tests/C.lean
git add tests; git commit -qm suite; good=$(git rev-parse HEAD)
echo d > d; git add d; git commit -qm good4
touch BAD2; git add BAD2; git commit -qm "bad2" -m "Swarm-Agent: culprit2"; bad=$(git rev-parse --short=10 HEAD)
echo e > e; git add e; git commit -qm good5; echo f > f; git add f; git commit -qm good6
! ci/ci-bisect.sh here run HEAD > "$d/5.out" || fail "the suite passes with BAD2: $(cat "$d/5.out")"
: > "$TRACE"; ci/ci-bisect.sh "$good" HEAD run > "$d/6.out" || fail "bisect by section: $(cat "$d/6.out")"
grep -q '^bisect-check .* result=failed .* section=B ' "$d/6.out" && [ "$(grep -c '^bisect-step .* section=B ' "$d/6.out")" = 2 ] &&
  grep -q "^bisect .* steps=2 culprit=$bad author=culprit2 section=B " "$d/6.out" || fail "bisect by section B does not name $bad: $(cat "$d/6.out")"
[ "$(sort -u "$TRACE")" = B ] || fail "a section bisect ran other sections: $(tr '\\n' ' ' < "$TRACE")"
git rm -q BAD2; git commit -qm fix; good=$(git rev-parse HEAD)
touch BAD3; git add BAD3; git commit -qm "bad3" -m "Swarm-Agent: culprit3"; bad=$(git rev-parse --short=10 HEAD)
echo g > g; git add g; git commit -qm good7
! ci/ci-bisect.sh here run HEAD > "$d/7.out" || fail "the suite passes with BAD3: $(cat "$d/7.out")"
: > "$TRACE"; ci/ci-bisect.sh "$good" HEAD run > "$d/8.out" || fail "bisect falling back to the suite: $(cat "$d/8.out")"
grep -q '^bisect-check .* result=ok .* section=C ' "$d/8.out" && ! grep -q '^bisect-step .* section=' "$d/8.out" &&
  grep -q "^bisect .* culprit=$bad author=culprit3 subject" "$d/8.out" || fail "bisect of a failure section C does not show alone: $(cat "$d/8.out")"
grep -qx A "$TRACE" || fail "the fallback did not run the whole suite"
(
mkdir "$d/w2"; cd "$d/w2"; git init -q -b main; git config user.name ci-test; git config user.email ci-test@localhost
mkdir ci tests; cp "$src"/ci/ci-bisect.sh ci/
export CI_TEST_CMD=tests/suite.sh CI_STATE=$d/state2 TRACE=$d/trace2 CI_CAP_SLACK=2
mk() {
  suite; echo true > tests/A.lean; echo '[ ! -e SLOW ] || sleep 10; [ ! -e BADB ]' > tests/B.lean
  [ -z "${1:-}" ] || echo '[ ! -e BADN ]' > tests/N.lean
}
mk; git add .; git commit -qm base; good=$(git rev-parse HEAD)
step() { git add -A; git commit -qm "$1" -m "Swarm-Agent: $2"; }
echo 0 > f; step f0 x; echo 1 > f; step f1 x
mk N; touch BADN; step "add N" addN; sec_n=$(git rev-parse --short=10 HEAD)
echo 3 > f; step f3 x; touch BADB; step "break B" breakB; cb=$(git rev-parse --short=10 HEAD)
touch SLOW; step slow x; git rm -q SLOW; step fast x; echo 7 > f; step f7 x
for k in 8 9 10 11; do echo $k > f; step f$k x; done
[ "$(git rev-list --count "$good..HEAD")" = 12 ] || fail "scratch repo: not 12 commits"
! ci/ci-bisect.sh here run HEAD > "$d/10.out" || fail "w2: HEAD is green"
: > "$TRACE"; ci/ci-bisect.sh "$good" HEAD run > "$d/11.out" || fail "w2 bisect: $(cat "$d/11.out")"
grep -q '^bisect-check .* result=failed .* section=B,N ' "$d/11.out" || fail "w2: bad check: $(cat "$d/11.out")"
grep -q "^bisect .* culprit=$cb author=breakB section=B " "$d/11.out" || fail "w2: no culprit $cb for B: $(cat "$d/11.out")"
grep -q "^bisect .* culprit=$sec_n author=addN section=N .*section-added=$sec_n " "$d/11.out" || fail "w2: no culprit $sec_n (section-added) for N: $(cat "$d/11.out")"
[ "$(grep -c '^bisect ' "$d/11.out")" = 2 ] || fail "w2: not one bisect per section: $(cat "$d/11.out")"
grep -q '^bisect-step .* result=absent .*section=N ' "$d/11.out" || fail "w2: N absent at a step is not good: $(cat "$d/11.out")"
grep -q '^bisect-step .* result=skip .* note=over-cap-[0-9]*s section=B ' "$d/11.out" || fail "w2: the step over the cap is not skipped: $(cat "$d/11.out")"
[ "$(grep -c '^bisect-step ' "$d/11.out")" -le 14 ] || fail "w2: more than 14 steps: $(cat "$d/11.out")"
! grep -qx A "$TRACE" || fail "w2: a section bisect ran the whole suite"
)
echo "ok: ci-test: a test added mid-range is good before it (section-added), a step over the cap is skipped, one culprit per failing test"
(
export CI_TEST_CMD='test ! -e BAD' CI_STATE=$d/state3
unset TRACE
mkdir "$d/w3"; cd "$d/w3"; git init -q -b main; git config user.name ci-test; git config user.email ci-test@localhost
git remote add origin "$d/origin3.git"; git init -q --bare -b main "$d/origin3.git"
mkdir ci; cp "$src"/ci/ci-run.sh "$src"/ci/ci-bisect.sh ci/; git add ci; git commit -qm base; git push -q origin main
ci/ci-run.sh run > "$d/31.out" || fail "w3 base is not green: $(cat "$d/31.out")"
for k in 1 2; do echo $k > f$k; git add f$k; git commit -qm good$k; done
touch BAD; git add BAD; git commit -qm bad -m "Swarm-Agent: culpritR"
for k in 3 4; do echo $k > f$k; git add f$k; git commit -qm good$k; done; git push -q origin main
echo junk > untracked; echo changed > f1; git rm -q --cached f2; echo x >> f2
! ci/ci-run.sh run > "$d/32.out" 2> "$d/32.err" || fail "w3: red batch is green"
[ ! -e untracked ] && [ "$(cat f1)" = 1 ] && [ "$(cat f2)" = 2 ] || fail "w3: the work tree was not cleaned before the run"
echo 5 > f5; git add f5; git commit -qm good5; git push -q origin main
git clone -q "$d/origin3.git" "$d/w4"; git -C "$d/w4" config user.name ci-test; git -C "$d/w4" config user.email ci-test@localhost
cat > "$d/mv.sh" <<EOF
#!/usr/bin/env bash
n=\$(cat "$d/mv.n" 2> /dev/null || echo 0); echo \$((n + 1)) > "$d/mv.n"
[ \$n != 1 ] || ( cd "$d/w4"; git pull -q origin main; echo moved > moved; git add moved; git commit -qm moved; git push -q origin main )
test ! -e BAD
EOF
chmod +x "$d/mv.sh"; echo 0 > "$d/mv.n"; git -C "$d/w3" fetch -q origin
cd "$d/w3"; git rebase -q origin/main 2> /dev/null || true; good=$(git rev-parse origin/green)
CI_TEST_CMD="$d/mv.sh" CI_TIP=main:$(git rev-parse HEAD) ci/ci-bisect.sh "$good" HEAD build > "$d/34.out" || fail "w3: superseded bisect failed: $(cat "$d/34.out")"
grep -q '^bisect .* result=superseded tip=' "$d/34.out" && ! grep -q ' culprit=' "$d/34.out" && [ "$(grep -c '^bisect-step ' "$d/34.out")" = 2 ] || fail "w3: bisect did not stop at the moved tip after 2 steps: $(cat "$d/34.out")"
git -C "$d/w3" checkout -q --detach HEAD; echo 0 > "$d/mv.n"
echo "ok: ci-test: a run cleans the work tree first; a bisect stops (result=superseded) when the branch moves"
)

CLAIM=${CLAIM:-$HOME/.local/bin/claim}
if [ -x "$CLAIM" ]; then
(
export XDG_STATE_HOME=$d/claim-state XDG_CONFIG_HOME=$d/claim-config CLAIM CI_JOBFILE=$d/claimed.pids CI_WHO=hpl-ci-test CI_CORES=1 CI_MEM=1 CI_KILL_GRACE=1
printf '#!/usr/bin/env bash\nsleep 3137\n' > "$d/sleeper.sh"; chmod +x "$d/sleeper.sh"; export CI_CMD=$d/sleeper.sh
held() { "$CLAIM" show here 2> /dev/null | grep -c hpl-ci-test || true; }
for how in term kill cancel; do
  setsid "$src/ci/ci-claimed.sh" > "$d/cl-$how.out" 2>&1 & outer=$!
  pg=; alive() { [ -n "$pg" ] && [ -n "$(ps -o pid= --sid "$pg" 2> /dev/null)" ]; }
  for i in $(seq 100); do [ -s "$d/claimed.pids" ] && { read -r pg < "$d/claimed.pids"; break; }; sleep 0.2; done
  for i in $(seq 100); do alive && [ "$(held)" -ge 1 ] && break; sleep 0.2; done
  alive && [ "$(held)" -ge 1 ] || fail "cancel($how): the job or its claim did not start: $(cat "$d/cl-$how.out") claims=$(held)"
  case $how in term) kill -TERM $outer ;; kill) kill -KILL $outer ;; cancel) kill -KILL $outer; "$src/ci/ci-claimed.sh" --cancel ;; esac
  for i in $(seq 60); do [ "$(held)" = 0 ] && ! alive && break; sleep 0.25; done
  [ "$(held)" = 0 ] && ! alive || fail "cancel($how): a claim or process is left: claims=$(held) procs=$(ps -o pid= --sid "$pg" | wc -l)"
done
echo "ok: ci-test: a cancelled job (TERM to the job's script; a KILL of it alone; the --cancel step after a KILL) leaves no claim and no process"
)
else echo "skip: ci-test: cancel check needs $CLAIM"; fi
echo "ok: ci-test: a lake test failure bisected with test B alone (2 steps, no other test run); test C passing alone on the bad commit: whole suite"
echo "ok: ci-test: a red run reports the red stage and the green..head range without bisecting"
echo "ok: ci-test: a batch with a code file runs cached; the first run and one past CI_UNCACHED_EVERY are uncached"
