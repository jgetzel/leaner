No comments or documentation in the repo; code explains itself. Agents write prose only where a human asked for it: this file (with approval), commit messages and board tasks.

## Pace

The goal is a working proof of concept: progress beats a green main or every row staying fast. Move fast. Main may be red: CI checks every landing, green is the checked branch, and CI never reverts. A red stage becomes a "main red" task that is fixed forward; mark it done with the fix's sha once it is on main.

- Reason about what code does by reading it. Code whose behaviour you can't predict from reading is badly written: simplify it rather than test around it.
- While working, run `tools/lint.sh`: it builds the modules you edited and lints them; fix what it reports. If you change a signature, type or structure, find its users by reading and build those modules too.
- Before landing, nothing more: no full build and no tests. Build `leaner` only when the change is to the driver, runtime or build, or for one measurement at the end that you report. CI builds everything and runs the tests, fuzz, C comparison and gate after landing.
- Measure instruction counts (`instructions:u`, `ci/compile-metric.sh`) on the machine you are on: load barely moves them. Wall time is only for the published benchmark.
- Say in the commit message what the change does to emitted C.
- Iteration time is part of the work: a slow development loop is a problem to fix, not a wait to sit through.
- To debug a pass, dump its input with `-Z dump-input=PASS` and run it alone with `leaner pass`; don't rebuild a program to see what one pass does.
- Wait on a running job with one long wait, not repeated polls.
- Land: rebase once, when the task is done: `git rebase origin/main`, then in the main checkout `git pull -q --ff-only origin main`, `git merge --ff-only <branch>`, `git push origin main`.

## Architecture

- A pass or builder is a pure function whose type names everything it reads. Below the driver there is no `CoreM`, IO, refs, global state or option reads: the driver reads options once into an explicit record and passes it down.
- A memo is a pure function of a hashed input, never a table kept valid by convention.
- Code whose result depends on order, round count or a search is rewritten as a function of its inputs.
- hpl's own speed comes from hpl compiling pure code well. Never make hpl's code less pure to make it run faster.

## The most general form

For passes, optimisations and proofs alike, build the most general form that holds, not only the case in front of you.

- Before writing a rule for one function, type, primitive or benchmark, name the general shape it is an instance of and implement that.
- Choose the design you would write from scratch today. Diff size, the number of files or proofs touched, and the work of restating them are not reasons to choose a design.
- If the right change is bigger than your task, make it, and say so in your report.
- When a general version lands, delete the special cases it covers.

## Correctness

- No `sorry`, `native_decide`, `bv_decide` or new axioms; `grind` is allowed.
- Outside the supported subset hpl gives a compile error, never wrong code or a silent fallback.
- A change that makes a pass optimise less lands without a speed check; list the lost cases in the commit message.

## Performance

- Natural functional Lean must be fast as written: no "rewrite it with `modify`" answers, no hand-written C standing in for library code, no rule keyed on a function's name. A library function hpl cannot compile is a bug.
- Release builds favour run speed over compile time; only dev builds trade the other way.

## Specs

- Specs are suspended until the proof of concept stands. A new pass or module needs no Spec. A spec of changed or deleted code is restated or deleted with it; when `tools/lint.sh` reports the lock stale, regenerate it with `lake env .lake/source-check/bin/source-check lock --write tests/source-check/statements.lock`.
- The proofs were removed after tag proofs-last-2026-12-17; that commit has them.
- Hpl/Specs/Goals.lean states the whole compiler; changing it needs the user's approval.
- Prefer regular code that a later proof can follow; a checker that refuses bad output is only a stopgap.
- A test of deleted code is deleted with it.

## Shell

- Other agents run the same scripts: never find or wait on processes with `pgrep -f`, and never signal a PID list you collected. Wait on and stop only what you started (its PID, process group or systemd unit).
