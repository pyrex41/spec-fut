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
      core = [ ./compiler.rkt ./multi-compiler.rkt ./multi-rules.rkt ./core.rkt ./sequent.rkt ./protocol-rules.rkt ./vc-scope.rkt
               ./ledger-rules.rkt ./ledger-policy.rkt ./ledger.json ./ledger-legacy.json ./ledger-v2.json ./diagnostics.rkt ];
      layout = [ ./layout.rkt ./checkout.json ./vc-scope.rkt ./diagnostics.rkt ];
      rollout = [ ./rollout-compiler.rkt ./rollout-spec.rkt ./diagnostics.rkt ];
      qcore = [ ./q-schema.json ./q-schema.rkt ./q-core.rkt ./q-rules.rkt ./q-datalog.rkt ./q-compiler.rkt ./queries.json
                ./sequent.rkt ./vc-scope.rkt ./diagnostics.rkt ./store-schema.rkt ];
      native = [ ./platform.h ./worker_app.c ];
      posix = native ++ [ ./platform_posix.c ];
      solo5 = native ++ [ ./platform_solo5.c ./solo5_abi.h ./vendor/solo5/solo5.h ];
      env = p: { PLTCOLLECTS = "${rosette}:"; nativeBuildInputs = [ p.racket p.z3 ]; };
      sqliteDeps = p: [ p.sqlite ]
        ++ nixpkgs.lib.optional (p.sqlite ? dev) p.sqlite.dev
        ++ nixpkgs.lib.optional (p.sqlite ? bin) p.sqlite.bin;
      pgDeps = p: [ p.postgresql ]
        ++ nixpkgs.lib.optional (p.postgresql ? dev) p.postgresql.dev
        ++ nixpkgs.lib.optional (p.postgresql ? lib) p.postgresql.lib
        ++ nixpkgs.lib.optional (p.postgresql ? pg_config) p.postgresql.pg_config;
    in {
      packages = each (system: let p = nixpkgs.legacyPackages.${system}; in {
        checkout = p.runCommand "checkout-css" (env p) ''
          cd ${source layout}
          mkdir -p $out
          racket layout.rkt checkout.json $out/checkout.css
        '';
        queries = p.runCommand "verified-queries" (env p) ''
          cd ${source qcore}
          mkdir -p $out
          racket q-compiler.rkt q-schema.json queries.json $out
        '';
        ledger-worker-legacy = p.runCommandCC "ledger-worker-legacy" (env p) ''
          work=$PWD
          cd ${source (core ++ posix)}
          racket compiler.rkt ledger-legacy.json "$work" ledger-policy.rkt
          mkdir -p $out/bin
          cc -std=c99 -Os -I"$work" worker_app.c platform_posix.c -o $out/bin/ledger-worker
          strip $out/bin/ledger-worker
        '';
        default = p.runCommandCC "ledger-worker" (env p) ''
          work=$PWD
          cd ${source (core ++ posix)}
          racket compiler.rkt ledger.json "$work" ledger-policy.rkt
          mkdir -p $out/bin
          cc -std=c99 -Os -DLEDGER_MULTI -I"$work" worker_app.c platform_posix.c -o $out/bin/ledger-worker
          strip $out/bin/ledger-worker
        '';
      } // nixpkgs.lib.optionalAttrs (p.stdenv.hostPlatform.isLinux && p ? solo5) {
        ledger-solo5 = p.runCommandCC "ledger-solo5" {
          PLTCOLLECTS = "${rosette}:";
          nativeBuildInputs = [ p.racket p.z3 p.solo5 ];
        } ''
          work=$PWD
          cd ${source (core ++ solo5 ++ [ ./solo5-manifest.json ./solo5-run.sh ])}
          racket compiler.rkt ledger.json "$work" ledger-policy.rkt
          tool="${p.stdenv.hostPlatform.parsed.cpu.name}-solo5-none-static"
          solo5-elftool gen-manifest solo5-manifest.json "$work/manifest.c"
          "$tool-cc" -std=c99 -Wall -Wextra -Werror -Os -DLEDGER_MULTI -I"$work" -c worker_app.c -o "$work/worker.o"
          "$tool-cc" -std=c99 -Wall -Wextra -Werror -Os -DLEDGER_MULTI -I"$work" -c platform_solo5.c -o "$work/platform.o"
          "$tool-cc" -c "$work/manifest.c" -o "$work/manifest.o"
          mkdir -p $out/bin $out/share
          "$tool-ld" -z solo5-abi=hvt "$work/manifest.o" "$work/worker.o" "$work/platform.o" -o "$out/share/ledger.hvt"
          "$tool-ld" -z solo5-abi=spt "$work/manifest.o" "$work/worker.o" "$work/platform.o" -o "$out/share/ledger.spt"
          cp solo5-manifest.json "$out/share/manifest.json"
          cp solo5-run.sh "$out/bin/solo5-run"
        '';
      });
      checks = each (system: let
        p = nixpkgs.legacyPackages.${system};
        check = name: files: tools: libs: cmd: p.runCommandCC name {
          PLTCOLLECTS = "${rosette}:";
          nativeBuildInputs = [ p.racket p.z3 ] ++ tools;
          buildInputs = libs;
        } ''
          export PLTUSERHOME="$TMPDIR/racket-user"
          cd ${source files}
          ${cmd}
          touch $out
        '';
      in {
        compiler = check "compiler-check" (core ++ rollout ++ layout ++ qcore ++ [ ./cegis.rkt ])
          [ p.maude ] [] "raco test core.rkt sequent.rkt compiler.rkt protocol-rules.rkt layout.rkt rollout-compiler.rkt cegis.rkt q-core.rkt q-rules.rkt q-datalog.rkt q-compiler.rkt";
        rollout = check "rollout-check" (rollout ++ [ ./check-rollout.sh ./rollout.maude ./ledger_rollout.lfe ])
          [ p.maude ] [] "sh check-rollout.sh";
        layout = check "layout-check" (layout ++ [ ./check-layout.sh ./check-layout.rkt ]) [] [] "sh check-layout.sh";
        solo5-abi = check "solo5-abi-check" (core ++ solo5 ++ [ ./check-solo5.sh ./solo5-mock.c ]) [] [] "sh check-solo5.sh";
        dst = check "dst-check" (core ++ rollout ++ native ++ [ ./platform_dst.c ./check-dst.sh ./check-native.sh ]) [] [] "sh check-dst.sh";
        ledger = check "ledger-check" (core ++ rollout ++ posix ++ [ ./check-ledger.sh ./check-native.sh ./ledger_ctl.lfe ./ledger_sup.lfe
          ./ledger_wire.erl ./ledger_journal.erl ./ledger_store.erl ./ledger_store_journal.erl ./ledger_store_sim.erl ./ledger_store_pg.erl ./store-schema.rkt ./schema.sql ./ledger_store_check.erl ./ledger_migration_check.erl ./shadow-fault.c ./oracle.rkt ./check-multi.sh ./multi-oracle.rkt ./check-mutations.rkt ]) [ p.beam27Packages.lfe p.beam27Packages.erlang ] []
          "sh check-ledger.sh";
        query = check "query-check" (qcore ++ core ++ layout ++ rollout ++ [ ./cegis.rkt ./q-oracle.rkt ./q_sqlite_runner.c ./check-query.sh ])
          ([ p.maude p.pkg-config ] ++ sqliteDeps p) (sqliteDeps p)
          "sh check-query.sh";
        postgres = check "postgres-check" (qcore ++ core ++ rollout ++ posix ++ [ ./check-postgres.sh ./q-oracle.rkt ./q_pg_runner.c ./q_sqlite_runner.c ./pg_port.c
          ./ledger_ctl.lfe ./ledger_sup.lfe ./ledger_wire.erl ./ledger_journal.erl ./ledger_store.erl ./ledger_store_journal.erl ./ledger_store_sim.erl ./ledger_store_pg.erl ./ledger_pg_port.erl ./ledger_pg_check.erl ])
          ([ p.beam27Packages.lfe p.beam27Packages.erlang p.pkg-config ] ++ pgDeps p ++ sqliteDeps p)
          (pgDeps p ++ sqliteDeps p)
          "sh check-postgres.sh";
      });
    };
}
