# Leaner

Research prototype, under heavy development. Not ready for production use: its correctness is not yet established, and the code and its interfaces change often.

Leaner is an optimizing compiler from Lean 4 to C, with its own runtime and allocator. It infers Rust-style ownership (owned, borrowed, exclusive) over ordinary unannotated Lean, which removes reference counting and lets updates happen in place, and it uses native data layouts. It was written mostly by coding agents (Claude, then Codex). Much of the code still uses the working name, hpl (high-perf-lean).

The aim is that code an agent writes in Lean, with proofs, can also be fast enough for production.

## Results

- lang-bench wall time on a Ryzen 5 5600X, Dec 20 2026, this release: geometric mean 0.34x stock Lean's time and 0.98x Rust's over 36 programs, from 0.17x Rust (binarytrees) to 9.6x (vec3). The table is in [lang-bench's RESULTS.md](https://github.com/jgetzel/lang-bench/blob/main/RESULTS.md).
- [lean-sqlite](https://github.com/jgetzel/lean-sqlite), release build: all 8 workloads correct, with about 35% fewer runtime instructions than stock Lean with Clang.

The benchmark programs and tools are in [lang-bench](https://github.com/jgetzel/lang-bench).

## Limitations

- Correctness still has much to be desired, including the inability to self-host. The codebase is changing fast and is unstable.
- A fresh release build costs about 10x stock Lean's instructions, and incremental release builds are still much slower than stock Lean.
- The compiler's proofs were removed while the architecture settles.
- The runtime lacks processes, sockets and async.
- It is several times slower than Rust on small floating-point vector and matrix code.

## Build and run

The Lean toolchain is pinned in `lean-toolchain` (leanprover/lean4:v4.37.0-rc2). `flake.nix` provides a development shell with the toolchain, clang and the other tools.

Build the compiler:

    nix develop -c lake build leaner

The binary is `.lake/build/bin/leaner`.

Build a Lake project with Leaner: `examples/project` is a template (`nix flake init -t github:jgetzel/leaner`). Its flake wraps `lake` so that:

    nix build            # release profile
    nix build .#dev      # dev profile
    nix develop -c lake build -R -Kbuild=release

`examples/project` links raylib and libpq from nixpkgs.

Compile one file to C, as lang-bench does (`tools/walltime-build.sh` in lang-bench):

    LEAN_PATH=.lake/build/lib/lean .lake/build/bin/leaner Main.lean -o main.c --runtime leaner

`leaner pass list` prints the names of the compiler's passes, and `-Z dump-input=PASS` dumps a pass's input.

Scripts for tests, fuzzing and the C comparison are in `ci/` and `tests/`; `ci/smoke.sh` builds Leaner and runs the Lake test and a short fuzz run.

## Open questions

- **Verified correctness**: The compiler's proofs were removed while its architecture settles. How should end-to-end soundness be stated for a compiler that emits C, and how much of clang and the runtime has to stay trusted? Can per-pass proofs replace the checkers that now refuse bad output?
- **Runtime coverage**: The runtime has no processes, sockets or async. How much of Lean's IO and Task API can a runtime cover whose only trusted code is at the OS boundary?
- **Objects on the stack**: Values up to 128 bytes are unboxed, but heap objects never move to the stack. Can escape and lifetime analysis on the inferred ownership place objects on the stack when that is provably safe, in a form a proof can follow?
- **Small numeric arrays**: Small fixed-length Float vectors and matrices are much slower than in Rust. How should layout pick flat, SIMD-friendly representations for ordinary `Vector` and `Array` code?
- **Compile time**: Builds take longer than stock Lean's, release builds especially. How close can development builds get to `lean -c`?
- **More targets**: Only x86-64 Linux is tested. Windows, WebAssembly and freestanding targets (consoles, no OS) need per-target data and a runtime that does not assume Linux.
- **Visible ownership**: Ownership is inferred silently. Should the editor show it, and should programmers be able to state ownership and have it checked?
- **Refusals**: Outside its supported subset Leaner refuses with a compile error instead of miscompiling. Which Lean features and library functions does it still refuse? Each refusal of library code is a bug to fix.
- **Front end**: Leaner starts from Lean's own intermediate form and has a typed front end of its own behind `-Z typed`. Should it own more of the pipeline, eventually down to native code generation?
- **Upstreaming**: Which parts, such as ownership inference, reuse and layout, could Lean's own compiler adopt?

## Acknowledgments

Leaner builds on Lean 4 and its compiler, and on the work of the Lean developers. It draws on:

- Sebastian Ullrich and Leonardo de Moura, *Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming* (IFL 2019): reference counting, borrow inference and reset/reuse in Lean, which Leaner's ownership inference extends.
- Alex Reinking, Ningning Xie, Leonardo de Moura and Daan Leijen, *Perceus: Garbage Free Reference Counting with Reuse* (PLDI 2021); Anton Lorenzen and Daan Leijen, *Reference Counting with Frame Limited Reuse* (ICFP 2022); Anton Lorenzen, Daan Leijen and Wouter Swierstra, *FP²: Fully in-Place Functional Programming* (ICFP 2023).
- Rust, whose ownership model (owned, borrowed, exclusive) Leaner infers instead of asking the programmer to write it.
- mimalloc, by Daan Leijen, Benjamin Zorn and Leonardo de Moura, which Leaner vendors in `third-party/`.

Closely related work: Anton Lorenzen, Leo White, Stephen Dolan, Richard A. Eisenberg and Sam Lindley, *Oxidizing OCaml with Modal Memory Management* (ICFP 2024), on ownership and locality in a functional language; and CertiCoq and Œuf, verified compilers from Coq to C, the kind of guarantee Leaner aims for. The benchmark programs come from Koka's benchmarks, the Computer Language Benchmarks Game and kostya/benchmarks; lang-bench lists their sources and licenses.

## Contributing

A one-person research project: bug reports are welcome, outside pull requests are not taken for now.
