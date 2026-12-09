# G2S-00: the pinned Shen toolchain (G2S-DESIGN §6, Rev1 C10; G2S-DAG row G2S-00).
#
# Every input is a fixed-output fetch with a pinned hash; nothing touches the network during a
# build (no curl, unlike shen-jit's tools/ci-deps.sh).
#   1. kernel  ShenOSKernel-43.7.tar.gz, sha256 55911dd9...e487 (= shen-jit tools/ci-deps.sh
#              KERNEL_SHA256 at 02c7dd31).
#   2. source  tizoc/shen-jit at 02c7dd31ff9402c1e00f6bd2823bca591d5ddbb5 ("Release 0.12").
#   3. seed    route (a): the 0.12 release asset shen-jit-0.12.tar.gz (`make dist`), sha256
#              71a895cb...59d5. Only its generated/ tree is used: it is copied into the git source,
#              and `make check-generated` compares it against the SOURCE's generated.sha256, so a
#              seed whose stage-0 files differ from the manifest fails the build. (Route (b), the
#              v0.1 bootstrap binaries, is not used.)
#   4. outputs shen-jit and shen-jit-stlib (`make stlib`), plus thorn-run (nix/thorn-run.sh, the
#              G2S-R5 runner) and the kernel tree under share/shen/kernel.
#
# Kernel identity. With route (a) the image's kernel comes from the seed's precompiled stage 0,
# so `(version)` alone cannot see the kernel tarball, and the 43.4 kernel's THORN20.shen has the
# same bytes as 43.7's. The kernel derivation therefore asserts (a) VERSION = 43.7 and (b) the
# kernel's klambda/stlib.kl hash equals the `stlib/stlib.kl` line of the source's
# generated.sha256 (817d17f9...): that ties the tarball to the seed. ShenOSKernel-43.4.tar.gz
# (sha256 15e7972e...2756) fails both. THORN20.shen is asserted at its full sha256
# ddc357841491be70ecea12739d96b4156c4573881ae4955616653e83663f9e3a (TOOLCHAIN-PEER's "...a9e70f"
# suffix is wrong). checks/check-g2s-toolchain.sh re-asserts all of it from the outputs.
#
# Darwin: shen-jit is the runtime with its image appended. strip, or any fixup that rewrites the
# binary, would drop the image, so the build installs with plain cp and skips the fixup phase.
{ pkgs }:
let
  kernelVersion = "43.7";
  thornSha256 = "ddc357841491be70ecea12739d96b4156c4573881ae4955616653e83663f9e3a";
  kernelTarball = pkgs.fetchurl {
    url = "https://github.com/Shen-Language/shen-sources/releases/download/shen-${kernelVersion}/ShenOSKernel-${kernelVersion}.tar.gz";
    sha256 = "55911dd95b719aa0eaeff8fbd926fcbbb9cfafab04dc01f6e283750b9461e487";
  };
  src = pkgs.fetchFromGitHub {
    owner = "tizoc";
    repo = "shen-jit";
    rev = "02c7dd31ff9402c1e00f6bd2823bca591d5ddbb5";
    hash = "sha256-91m0hTOAY/PaiTC/PwQZ3EVBog4YOQTYOhjqOOXNYI4=";
  };
  seed = pkgs.fetchurl {
    url = "https://github.com/tizoc/shen-jit/releases/download/v0.12/shen-jit-0.12.tar.gz";
    sha256 = "71a895cbebb821413b6f016881bdb7edd69b42735a11b4f30d11a185b0de59d5";
  };
  kernel = pkgs.runCommand "shen-kernel-${kernelVersion}" { nativeBuildInputs = [ pkgs.coreutils pkgs.gnutar pkgs.gzip ]; } ''
    mkdir -p $out
    tar -C $out --strip-components=1 -xzf ${kernelTarball}
    v=$(cat $out/VERSION)
    test "$v" = "${kernelVersion}" || { echo "shen-kernel: VERSION is $v, not ${kernelVersion}" >&2; exit 1; }
    want=$(awk '$2 == "stlib/stlib.kl" {print $1}' ${src}/generated.sha256)
    got=$(sha256sum $out/klambda/stlib.kl | cut -d' ' -f1)
    test -n "$want" && test "$got" = "$want" ||
      { echo "shen-kernel: klambda/stlib.kl sha256 $got differs from the source manifest's $want" >&2; exit 1; }
    got=$(sha256sum $out/lib/thorn/THORN20.shen | cut -d' ' -f1)
    test "$got" = "${thornSha256}" ||
      { echo "shen-kernel: lib/thorn/THORN20.shen sha256 $got, want ${thornSha256}" >&2; exit 1; }
  '';
  shen-jit = pkgs.stdenv.mkDerivation {
    pname = "shen-jit";
    version = "0.12-kernel-${kernelVersion}";
    inherit src;
    nativeBuildInputs = [ pkgs.coreutils pkgs.gnutar pkgs.gzip pkgs.gnumake ];
    dontConfigure = true;
    dontStrip = true;
    dontFixup = true;
    postUnpack = ''
      mkdir seed
      tar -C seed --strip-components=1 -xzf ${seed}
      chmod -R u+w "$sourceRoot"
      cp -R seed/generated "$sourceRoot/generated"
      chmod -R u+w "$sourceRoot"
    '';
    buildPhase = ''
      runHook preBuild
      make check-generated 2>&1 | tee check-generated.log
      grep -q '^generated files match generated.sha256$' check-generated.log
      make all stlib
      runHook postBuild
    '';
    installPhase = ''
      runHook preInstall
      mkdir -p $out/bin $out/share/shen-jit $out/share/shen
      cp build/shen-jit build/shen-jit-stlib $out/bin/
      cp generated.sha256 $out/share/shen-jit/generated.sha256.source
      cp build/generated.sha256 $out/share/shen-jit/generated.sha256.built
      cp check-generated.log $out/share/shen-jit/
      cp tests/thorn.sh tests/thorn.expected tests/thorn-setup.shen $out/share/shen-jit/
      ln -s ${kernel} $out/share/shen/kernel
      sed -e "s|@stlib@|$out/bin/shen-jit-stlib|" -e "s|@kernel@|${kernel}|" \
          -e "s|@setup@|$out/share/shen-jit/thorn-setup.shen|" -e "s|@timeout@|${pkgs.coreutils}/bin/timeout|" \
          -e "s|@sh@|${pkgs.runtimeShell}|" ${./thorn-run.sh} > $out/bin/thorn-run
      chmod +x $out/bin/thorn-run
      runHook postInstall
    '';
    passthru = { inherit kernel src seed kernelVersion thornSha256; };
  };
in
shen-jit
