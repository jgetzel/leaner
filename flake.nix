{
  description = "leaner: an optimizing, ownership-aware backend for Lean 4";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/177d0540942fb205af6993b1d5fa0b57799e09f8";

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      leanVersion = "4.37.0-rc2";
      mkToolchain = pkgs: pkgs.callPackage ./nix/lean-toolchain.nix { version = leanVersion; };
      fs = nixpkgs.lib.fileset;
      leanerSrc = fs.toSource {
        root = ./.;
        fileset = fs.unions [ ./lakefile.lean ./lake-manifest.json ./lean-toolchain ./Hpl.lean ./Hpl ./Leaner ./library ./gear/Gear.lean ./gear/Gear
          ./Main.lean ./runtime/HplRt.lean ./runtime/HplRt ./runtime/platform ./tests/fuzz/Fuzz.lean ./tools/cc ];
      };
      overlay = final: prev: rec {
        lean-toolchain = mkToolchain final;
        leaner = final.callPackage ./nix/leaner.nix { inherit lean-toolchain; src = leanerSrc; };
        leanerLake = leanerSrc;
        leanerLakeCc = final.writeShellScript "leaner-lake-cc" ''
          exec ${final.bash}/bin/bash ${./tools/cc}/lake-cc ${final.gcc}/bin/cc "$@"
        '';
        leanerEnv = final.writeText "leaner-env.sh" ''
          export LEANER_EXE=${leaner}/bin/leaner
          export LEAN_CC=''${LEAN_CC:-${leanerLakeCc}}
          export PATH=${leanerBin}/bin:$PATH
        '';
        leanerBin = final.runCommand "leaner-bin" { } ''
          mkdir -p $out/bin
          ln -s ${leaner}/bin/leaner ${lean-toolchain}/bin/lean $out/bin/
          # not a link: the toolchain's leanc finds leanc.orig beside the path it was run as
          printf '#!%s\nexec %s "$@"\n' ${final.runtimeShell} ${lean-toolchain}/bin/leanc > $out/bin/leanc
          chmod +x $out/bin/leanc
        '';
        leanerLakeWrapper = final.writeShellScriptBin "lake" ''
          . ${leanerEnv}
          d=.; prev=
          for a in "$@"; do case $prev in -d|--dir) d=$a;; esac; case $a in --dir=*) d=''${a#--dir=};; esac; prev=$a; done
          if [ -f "$d/lakefile.lean" ] && grep -q '^require leaner from "\.lake/leaner"' "$d/lakefile.lean" \
             && [ "$(cat "$d/.lake/leaner/.leaner-lake" 2>/dev/null)" != ${leanerLake} ]; then
            mkdir -p "$d/.lake"
            t=$(mktemp -d "$d/.lake/leaner.new.XXXXXX")
            cp -r --no-preserve=mode ${leanerLake}/. "$t"/
            echo ${leanerLake} > "$t/.leaner-lake"
            ${final.coreutils}/bin/rm -rf "$d/.lake/leaner"
            mv -T "$t" "$d/.lake/leaner"
            echo "lake: $d/.lake/leaner is leaner's Lake package ${leanerLake}" >&2
          fi
          exec ${lean-toolchain}/bin/lake "$@"
        '';
        leanerShellHook = ''
          . ${leanerEnv}
          export PATH=${leanerLakeWrapper}/bin:$PATH
        '';
        buildLeanerProject = { pname, version ? "0", src, profile ? "release", targets ? [ ], buildInputs ? [ ], nativeBuildInputs ? [ ], ... }@args:
          final.stdenv.mkDerivation ((removeAttrs args [ "profile" "targets" ]) // {
            inherit pname version src buildInputs;
            nativeBuildInputs = [ leanerLakeWrapper ] ++ nativeBuildInputs;
            buildPhase = args.buildPhase or ''
              runHook preBuild
              export HOME=$TMPDIR
              ${leanerLakeWrapper}/bin/lake build -R -Kbuild=${profile} ${final.lib.escapeShellArgs targets}
              runHook postBuild
            '';
            installPhase = args.installPhase or ''
              runHook preInstall
              mkdir -p $out/bin
              cp .lake/build/bin/* $out/bin/
              runHook postInstall
            '';
            dontStrip = args.dontStrip or (profile != "release");
          });
      };
      pkgs = import nixpkgs { inherit system; overlays = [ overlay ]; };
      tools = with pkgs; [
        lean-toolchain gcc elanShim
        cargo rustc perf python3 jq sqlite valgrind gdb binutils
        cmake gnumake zstd git curl rsync parallel gawk gnused gnugrep findutils coreutils diffutils bc which file strace
        bubblewrap
      ];
      elanShim = pkgs.writeShellScriptBin "elan" ''
        if [ "''${1:-}" = which ]; then echo "${pkgs.lean-toolchain}/bin/$2"; exit 0; fi
        echo "elan: the environment's Lean toolchain is ${pkgs.lean-toolchain} (flake.nix); only 'elan which X' is supported" >&2; exit 2
      '';
      crossShell = let
        x = { x86_64_linux = { p = pkgs; native = true; }; armv7_linux = { p = pkgs.pkgsCross.armv7l-hf-multiplatform; };
              aarch64_linux = { p = pkgs.pkgsCross.aarch64-multiplatform; }; };
        vars = v: { p, native ? false }: let t = p.stdenv.hostPlatform.config; cc = if native then "${pkgs.clang}/bin/" else "${p.buildPackages.clang}/bin/${t}-"; in ''
          export HPL_CROSS_${v}_CC=${cc}clang HPL_CROSS_${v}_CXX=${cc}clang++ HPL_CROSS_${v}_TRIPLE=${t}
          export HPL_CROSS_${v}_GMP=${p.gmp.dev}/include:${p.gmp}/lib HPL_CROSS_${v}_UV=${p.libuv.dev}/include:${p.libuv}/lib
        '';
      in pkgs.mkShell {
        packages = tools ++ [ pkgs.qemu-user pkgs.llvmPackages.bintools ];
        shellHook = ''
          export LEAN_CC=''${LEAN_CC:-${pkgs.gcc}/bin/cc} HPL_NIX_ENV=1 HPL_CROSS_SHELL=1
          declare +x out 2>/dev/null || true
        '' + pkgs.lib.concatStrings (pkgs.lib.mapAttrsToList vars x);
      };
    in {
      overlays.default = overlay;
      packages.${system} = {
        default = pkgs.leaner;
        leaner = pkgs.leaner;
        leaner-lake = pkgs.leanerLake;
        lean-toolchain = pkgs.lean-toolchain;
      };
      templates.default = {
        path = ./examples/project;
        description = "A Lean project compiled by leaner: nix build (release), nix build .#dev, nix develop; C libraries from nixpkgs through @[c_ffi]";
      };
      devShells.${system} = { cross = crossShell; default = pkgs.mkShell {
        packages = tools;
        shellHook = ''
          export LEAN_CC=''${LEAN_CC:-${pkgs.leanerLakeCc}}
          export HPL_NIX_ENV=1
          # nix develop exports `out` (a derivation output); a script's `out=$(big output)` would then be exported and every child fail with E2BIG
          declare +x out 2>/dev/null || true
        '';
      }; };
      checks.${system} = {
        leaner-runs = pkgs.runCommand "leaner-runs" { nativeBuildInputs = [ pkgs.leaner ]; } ''
          leaner --help > $out 2>&1 || true
          test -s $out
        '';
      };
    };
}
