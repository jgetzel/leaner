#!/usr/bin/env bash
cd "$(dirname "$0")/.." || exit 2
J=
[ "${1:-}" != -j ] || { J=${2:?smoke: -j needs a number}; shift 2; }
lake build leaner >&2 || exit 2
if tests/lake/run.sh > .lake/smoke-lake.log 2>&1; then echo "lake: tests/lake/run.sh ok"
else echo "lake: FAILED: tests/lake/run.sh; last lines of .lake/smoke-lake.log follow; rerun: tests/lake/run.sh"; tail -5 .lake/smoke-lake.log; exit 1; fi
exec env RUNTIME="${RUNTIME:-leaner}" ALLOC="${ALLOC:-leaner}" tests/fuzz/fuzz.sh 150 201 ${J:+"$J"}
