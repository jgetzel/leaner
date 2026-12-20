{ stdenv, lib, lean-toolchain, gcc, coreutils, makeWrapper, src }:
let
  unwrapped = stdenv.mkDerivation {
    pname = "leaner-unwrapped";
    version = "0";
    inherit src;
    nativeBuildInputs = [ lean-toolchain gcc ];
    buildPhase = ''
      export HOME=$TMPDIR
      lake build leaner
    '';
    installPhase = ''
      mkdir -p $out/bin $out/lib $out/share/leaner
      cp -r runtime/platform $out/share/leaner/
      cp .lake/build/bin/leaner $out/bin/leaner
      cp -r .lake/build/lib/lean $out/lib/lean
    '';
  };
in
stdenv.mkDerivation {
  pname = "leaner";
  version = "0";
  nativeBuildInputs = [ makeWrapper ];
  dontUnpack = true;
  dontConfigure = true;
  dontBuild = true;
  installPhase = ''
    mkdir -p $out/bin
    ln -s ${unwrapped}/lib $out/lib
    for b in leaner; do
      makeWrapper ${unwrapped}/bin/$b $out/bin/$b \
        --prefix PATH : ${lib.makeBinPath [ lean-toolchain gcc coreutils ]} \
        --set-default LEANER_LEAN_PATH ${unwrapped}/lib/lean \
        --set-default LEANER_PLATFORM_DIR ${unwrapped}/share/leaner/platform
    done
  '';
  passthru = { inherit unwrapped; };
}
