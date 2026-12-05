{
  description = "Ledger projection compiler and offline qualification";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  inputs.rosette = { url = "github:emina/rosette/373c8c35e4a7667f38fce10cf0b74ae17de07f1d"; flake = false; };
  outputs = { self, nixpkgs, rosette }:
    let
      each = nixpkgs.lib.genAttrs [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      source = files: nixpkgs.lib.fileset.toSource {
        root = ./.;
        fileset = nixpkgs.lib.fileset.unions files;
      };
      core = [ ./compiler.rkt ./core.rkt ./sequent.rkt ./protocol-rules.rkt ./vc-scope.rkt
               ./ledger-rules.rkt ./ledger-policy.rkt ./ledger.json ./diagnostics.rkt ];
      layout = [ ./layout.rkt ./checkout.json ./vc-scope.rkt ./diagnostics.rkt ];
      rollout = [ ./rollout-compiler.rkt ./rollout-spec.rkt ./diagnostics.rkt ];
      native = [ ./platform.h ./worker_app.c ];
      posix = native ++ [ ./platform_posix.c ];
      env = p: { PLTCOLLECTS = "${rosette}:"; nativeBuildInputs = [ p.racket p.z3 ]; };
    in {
      packages = each (system: let p = nixpkgs.legacyPackages.${system}; in {
        checkout = p.runCommand "checkout-css" (env p) ''
          cd ${source layout}
          mkdir -p $out
          racket layout.rkt checkout.json $out/checkout.css
        '';
        default = p.runCommandCC "ledger-worker" (env p) ''
          work=$PWD
          cd ${source (core ++ posix)}
          racket compiler.rkt ledger.json "$work" ledger-policy.rkt
          mkdir -p $out/bin
          cc -std=c99 -Os -I"$work" worker_app.c platform_posix.c -o $out/bin/ledger-worker
          strip $out/bin/ledger-worker
        '';
      });
      checks = each (system: let
        p = nixpkgs.legacyPackages.${system};
        check = name: files: tools: cmd: p.runCommandCC name {
          PLTCOLLECTS = "${rosette}:";
          nativeBuildInputs = [ p.racket p.z3 ] ++ tools;
        } ''
          export PLTUSERHOME="$TMPDIR/racket-user"
          cd ${source files}
          ${cmd}
          touch $out
        '';
      in {
        compiler = check "compiler-check" (core ++ rollout ++ layout ++ [ ./cegis.rkt ])
          [ p.maude ] "raco test compiler.rkt protocol-rules.rkt layout.rkt rollout-compiler.rkt cegis.rkt";
        rollout = check "rollout-check" (rollout ++ [ ./check-rollout.sh ./rollout.maude ./ledger_rollout.lfe ])
          [ p.maude ] "sh check-rollout.sh";
        dst = check "dst-check" (core ++ rollout ++ native ++ [ ./platform_dst.c ./check-dst.sh ./check-native.sh ]) [] "sh check-dst.sh";
        ledger = check "ledger-check" (core ++ rollout ++ posix ++ [ ./check-ledger.sh ./check-native.sh ./ledger_ctl.lfe ./ledger_sup.lfe
          ./ledger_journal.erl ./shadow-fault.c ./oracle.rkt ]) [ p.beam27Packages.lfe p.beam27Packages.erlang ]
          "sh check-ledger.sh";
      });
    };
}
