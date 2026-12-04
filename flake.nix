{
  description = "Ledger specialization and live worker qualification";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  inputs.rosette = { url = "github:emina/rosette/373c8c35e4a7667f38fce10cf0b74ae17de07f1d"; flake = false; };
  outputs = { self, nixpkgs, rosette }:
    let each = nixpkgs.lib.genAttrs [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
    in {
      packages = each (system: let p = nixpkgs.legacyPackages.${system}; in {
        checkout = p.runCommand "checkout-css" { PLTCOLLECTS = "${rosette}:"; nativeBuildInputs = [ p.racket p.z3 ]; } ''
          mkdir -p $out
          cp ${./layout.rkt} layout.rkt
          cp ${./vc-scope.rkt} vc-scope.rkt
          racket layout.rkt ${./checkout.json} $out/checkout.css
        '';
        default = p.runCommandCC "ledger-worker" { PLTCOLLECTS = "${rosette}:"; nativeBuildInputs = [ p.racket p.z3 ]; } ''
          racket ${self}/compiler.rkt ${./ledger.json} generated ${self}/ledger-policy.rkt
          mkdir -p $out/bin
          cc -std=c99 -Os -Igenerated ${./worker.c} -o $out/bin/ledger-worker
        '';
      });
      checks = each (system: let p = nixpkgs.legacyPackages.${system}; in {
        rollout = p.runCommand "rollout-model-check" { nativeBuildInputs = [ p.maude ]; } ''
          cd ${self}
          sh check-rollout.sh > $out
        '';
        ledger = p.runCommandCC "ledger-check" {
          PLTCOLLECTS = "${rosette}:"; nativeBuildInputs = [ p.racket p.z3 p.beam27Packages.lfe p.beam27Packages.erlang ];
        } ''
          cd ${self}
          sh check.sh
          touch $out
        '';
      });
    };
}
