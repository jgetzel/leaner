{
  description = "hello: a Lean program compiled by Leaner";

  inputs.leaner.url = "git+https://github.com/jgetzel/leaner?ref=main&shallow=1";

  outputs = { self, leaner }:
    let
      system = "x86_64-linux";
      pkgs = import leaner.inputs.nixpkgs { inherit system; overlays = [ leaner.overlays.default ]; };
      libs = [ pkgs.raylib pkgs.libpq ];
      build = profile: pkgs.buildLeanerProject { pname = "hello"; src = self; inherit profile; buildInputs = libs; };
    in {
      packages.${system} = {
        default = build "release";
        dev = build "dev";
      };
      devShells.${system}.default = pkgs.mkShell {
        buildInputs = libs;
        shellHook = pkgs.leanerShellHook;
      };
    };
}
