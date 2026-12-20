{ stdenv, lib, fetchurl, zstd, autoPatchelfHook, gcc, makeWrapper, version }:
stdenv.mkDerivation {
  pname = "lean-toolchain";
  inherit version;
  src = fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
    hash = "sha256-IfbBlQdlovz9NNmSWQT+ADL4XKBgHfFHA3s4s/4KHOY=";
  };
  nativeBuildInputs = [ zstd autoPatchelfHook ];
  buildInputs = [ stdenv.cc.cc.lib ];
  dontConfigure = true;
  dontBuild = true;
  unpackPhase = "mkdir src && tar --zstd -xf $src -C src --strip-components=1 && cd src";
  installPhase = ''
    mkdir -p $out
    cp -a . $out
    cd $out/bin
    # leanc and lake: LEAN_CC defaults to the pinned gcc (leanc) or to bin/cc (lake)
    mv leanc leanc.orig
    mv lake lake.orig
    cat > cc <<'SH'
#!${stdenv.shell}
dir="''${BASH_SOURCE[0]%/*}"
exec "@gcc@/bin/cc" "$@" -L"$dir/../lib"
SH
    cat > leanc <<'SH'
#!${stdenv.shell}
dir="''${BASH_SOURCE[0]%/*}"
LEAN_CC="''${LEAN_CC:-@gcc@/bin/cc}" exec -a "$0" "$dir/leanc.orig" "$@" -L"$dir/../lib"
SH
    cat > lake <<'SH'
#!${stdenv.shell}
dir="''${BASH_SOURCE[0]%/*}"
LEAN_CC="''${LEAN_CC:-"$dir/cc"}" exec -a "$0" "$dir/lake.orig" "$@"
SH
    chmod +x cc leanc lake
    substituteInPlace cc leanc --subst-var-by gcc ${gcc}
  '';
  dontStrip = true;
  dontAutoPatchelf = true;
  postFixup = "addAutoPatchelfSearchPath $out/lib; autoPatchelf $out/bin";
}
