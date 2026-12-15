{
  description = "Ledger projection compiler, Q-IR query verifier, and offline qualification";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # FG prod is Aurora MySQL 3.14.0 (MySQL 8.0.46-compatible); mysql80 left nixpkgs-unstable at EOL,
  # so it comes from nixos-25.11, whose mysql80 is 8.0.46 (the same 8.0.x as prod, binary-cached).
  inputs.nixpkgs-mysql80.url = "github:NixOS/nixpkgs/nixos-25.11";
  inputs.rosette = { url = "github:emina/rosette/373c8c35e4a7667f38fce10cf0b74ae17de07f1d"; flake = false; };
  outputs = { self, nixpkgs, nixpkgs-mysql80, rosette }:
    let
      each = nixpkgs.lib.genAttrs [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      source = files: nixpkgs.lib.fileset.toSource {
        root = ./.;
        fileset = nixpkgs.lib.fileset.unions files;
      };
      core = [
        ./compiler/compiler.rkt ./compiler/kir-compile.rkt ./compiler/obligations-report.rkt ./compiler/sequent.rkt
        ./compiler/protocol-rules.rkt ./compiler/vc-scope.rkt ./compiler/kir-rules.rkt
        ./compiler/diagnostics.rkt ./specs/ledger-policy.rkt ./specs/ledger.json ./specs/ledger-v2.json
        ./compiler/residual.rkt ./compiler/residual-eval.rkt ./compiler/test-fixtures/residual-reader.rkt
        ./compiler/kir-sig.rkt ./compiler/test-fixtures/legacy-signature.rkt ./compiler/spec-compat.rkt
        ./compiler/prims.rkt ./compiler/kir-interp.rkt ./compiler/kir-dom.rkt
        ./compiler/kir-verify.rkt ./compiler/kir-contracts.rkt ./compiler/kir-pe.rkt ./compiler/kir-tv.rkt
        ./compiler/lower-erl.rkt
        ./compiler/lower.rkt ./compiler/lower-c.rkt ./compiler/abi.rkt
        # G2-15: the trusted erasure check, and the codec (checked) whose text
        # attributes and literal decoding the type elaborator in kir-rules.rkt uses.
        ./compiler/kir-erase-check.rkt ./compiler/codec-ref.rkt
        # G2-29: the effect-port judgment (support), which kir-verify calls.
        ./compiler/effect-sig.rkt
        # codec-ref.rkt requires q-coll.rkt and its tables since G2-30b (538decd).
        ./compiler/q-coll.rkt ./compiler/collation
      ];
      # G2-18 (G2-DESIGN §9): the ledger re-expressed in the K-IR v2 language. kir and
      # g1-mutants already take every specs/*.json (fileFilter).
      ledgerK2 = [ ./specs/ledger.k2.json ./specs/ledger-v2.k2.json ];
      layout = [ ./compiler/layout.rkt ./specs/checkout.json ./compiler/vc-scope.rkt ./compiler/diagnostics.rkt ];
      rollout = [ ./compiler/rollout-compiler.rkt ./specs/rollout-spec.rkt ./compiler/diagnostics.rkt ];
      # G2-20: the NULL/3VL corpus (schema with nullable columns, queries, seed and
      # cases), read by check-query.sh step 6, check-postgres.sh, check-q-mutants.sh
      # (nsym, nconc) and the q-dom/q-core/q-rules unit tests; classified `out` in
      # tcb-report.sh, so kir carries it for the classification gate's existence test.
      qnull = [ ./checks/qnull/schema.json ./checks/qnull/queries.json ./checks/qnull/corpus.json ];
      # G2-22b′: the collation corpus (schema with collated columns and text domains, queries, seed,
      # cases and dup-key rows), read by checks/check-pg-coll.sh (postgres) and the q-rules/q-render
      # unit tests; classified `out` in tcb-report.sh.
      qcoll = [ ./checks/qcoll/schema.json ./checks/qcoll/queries.json ./checks/qcoll/corpus.json ];
      # G2-24′: the pagination corpora (2002 rows, SQLite + PG; enum and collated keys, PG only; the EXPLAIN
      # cases), read by checks/check-pg-page.sh (postgres) and the q-rules unit tests (must_reject);
      # classified `out` in tcb-report.sh.
      qpage = [ ./checks/qpage/schema.json ./checks/qpage/queries.json ./checks/qpage/corpus.json
        ./checks/qpage/pg-schema.json ./checks/qpage/pg-queries.json ./checks/qpage/pg-corpus.json ./checks/qpage/explain.json ];
      # G2-25′: the aggregate corpus (schema, queries, seed, cases, must_reject, hand-rendered PG), read by
      # checks/check-pg-agg.sh (postgres) and the q-rules unit tests (QM-24); classified `out` in tcb-report.sh.
      qagg = [ ./checks/qagg/schema.json ./checks/qagg/queries.json ./checks/qagg/corpus.json ];
      qcore = qnull ++ qcoll ++ qpage ++ qagg ++ [
        ./specs/q-schema.json ./specs/queries.json ./compiler/q-schema.rkt ./compiler/q-core.rkt
        ./compiler/q-interp.rkt ./compiler/q-dom.rkt ./compiler/q-rules.rkt ./compiler/q-datalog.rkt ./compiler/q-compiler.rkt
        ./compiler/sequent.rkt ./compiler/vc-scope.rkt ./compiler/diagnostics.rkt ./compiler/store-schema.rkt
        # G2-21′: the SQL renderer split from q-core (checked; differential postgres, mutant QM-10p),
        # and q-import with its fixture, which q-compiler --pg-typed (typed PG DDL) and q-render's
        # unit tests read.
        ./compiler/q-render.rkt ./compiler/q-import.rkt ./compiler/test-fixtures/q-import-schema.json
        # G2-23′: the SQL error-class table (checked; differential postgres, mutant SC-1), read by
        # q-render.rkt (the SQLSTATEs a statement's savepoint catches).
        ./compiler/sql-classes.rktd
        # G2-22b′: q-schema/q-dom/q-rules take collations from q-coll (and Q-conc its tables), and
        # q-render's key functions come from coll-pg.rkt (checked; differential postgres, mutant CP-1).
        ./compiler/q-coll.rkt ./compiler/collation ./compiler/coll-pg.rkt
      ] ++ qNiProject;
      # G2-27: the project non-interference fixture (FG-shaped, synthetic; lane rule) and its untrusted
      # harness. query runs it (check-query.sh step 2b), q-mutants uses it as QM-17's catcher, and
      # cegis.rkt's tests read the schema (so every check over qcore sees it).
      qNiProject = [
        ./checks/q-ni-project.rkt ./checks/q-ni-project.schema.json
        ./checks/q-ni-project.queries.json ./checks/q-ni-project-leaks.queries.json
      ];
      native = [ ./worker/platform.h ./worker/worker_app.c ];
      posix = native ++ [ ./worker/platform_posix.c ];
      solo5 = native ++ [ ./worker/platform_solo5.c ./worker/solo5_abi.h ./worker/vendor/solo5/solo5.h ];
      runtime = [
        ./runtime/ledger_ctl.erl ./runtime/ledger_sup.erl ./runtime/ledger_wire.erl
        ./runtime/ledger_transport_port.erl ./runtime/ledger_journal.erl ./runtime/ledger_store.erl
        ./runtime/ledger_store_journal.erl ./runtime/ledger_store_sim.erl ./runtime/ledger_store_pg.erl
      ];
      docsSrc = [
        ./docs/build.rkt ./docs/style.css
        ./docs/README.md ./docs/kernel.md ./docs/queries.md
        ./docs/rollout.md ./docs/workers.md ./docs/cegis.md
        ./docs/lynx.md ./docs/boundaries.md
      ];
      env = p: { PLTCOLLECTS = "${rosette}:"; nativeBuildInputs = [ p.racket p.z3 ]; };
      sqliteDeps = p: [ p.sqlite ]
        ++ nixpkgs.lib.optional (p.sqlite ? dev) p.sqlite.dev
        ++ nixpkgs.lib.optional (p.sqlite ? bin) p.sqlite.bin;
      # G2-21′ (RATIFY 2026-12-11 Q2): the target is PostgreSQL 19, pinned to one major (nixpkgs
      # postgresql_19, 19.0 in the pinned input); checks/lib-s0-pg.sh asserts server_version_num major 19.
      pgDeps = p: [ p.postgresql_19 ]
        ++ nixpkgs.lib.optional (p.postgresql_19 ? dev) p.postgresql_19.dev
        ++ nixpkgs.lib.optional (p.postgresql_19 ? lib) p.postgresql_19.lib
        ++ nixpkgs.lib.optional (p.postgresql_19 ? pg_config) p.postgresql_19.pg_config;
      # MySQL 8.0 (FG prod is Aurora 3.14.0 = 8.0.46): mysql80 8.0.46 from the pinned nixos-25.11 input.
      mysqlDeps = p: [ nixpkgs-mysql80.legacyPackages.${p.stdenv.hostPlatform.system}.mysql80 ];
      dbSandbox = [ ./nix/db-sandbox.sh ];
      # G2-30a: the codec reference's differential (checks/check-codec.sh). PHP 8.2 from the same
      # pinned nixos-25.11 input as mysql80 (prod runs PHP 8.2.29; nixos-unstable dropped php82).
      phpRef = p: nixpkgs-mysql80.legacyPackages.${p.stdenv.hostPlatform.system}.php82;
      codecMutants = map (m: ./checks/mutants + "/${m}.patch") [ "QM-46" "QM-47" "VT17-F2" "QM-22" ];
      codecSrc = dbSandbox ++ [
        ./compiler/codec-ref.rkt ./checks/codec-diff.rkt ./checks/check-codec.sh ./checks/lib-s0.sh
        ./checks/codec/php-ref.php ./checks/codec/php-corpus.tsv ./checks/codec/php-fixtures.tsv
        ./checks/codec/text-corpus.tsv
        # G2-30b: text-key is intern(q-coll key_c), so the codec loads q-coll and its pinned tables;
        # the codec-key leg reads checks/codec/key-corpus.tsv.
        ./compiler/q-coll.rkt ./compiler/collation ./checks/codec/key-corpus.tsv
      ] ++ codecMutants;
      # G2-19: q-import (checked), its differential harness, fixture, mutant and 0900 control.
      qImport = [
        ./compiler/q-import.rkt ./compiler/test-fixtures/q-import-schema.json
        ./checks/q-import-diff.rkt ./checks/check-q-import.sh
        ./checks/mutants/QI-1.patch ./checks/mutants/QI-0900.patch
      ];
      # G2-02: pre-initialized data dirs, built once per (server package, nix/db-sandbox.sh) and
      # copied per run. Each output holds data/, its SHA256SUMS manifest and the server-version line;
      # db-sandbox.sh refuses a copy whose manifest or server version does not match (see its header).
      # No TLS keys or server UUID are kept in the store.
      mysqlDatadir = p: p.runCommand "mysql80-datadir" { nativeBuildInputs = mysqlDeps p; } ''
        . ${./nix/db-sandbox.sh}
        mysql_datadir_build "$out"
      '';
      pgDatadir = p: p.runCommand "pg-datadir" { nativeBuildInputs = pgDeps p; } ''
        . ${./nix/db-sandbox.sh}
        pg_datadir_build "$out"
      '';
      # G2S-00: the pinned Shen toolchain (nix/shen-jit.nix): shen-jit 0.12 @ 02c7dd31 from source,
      # seeded by the 0.12 release's generated/ (checked by `make check-generated`), kernel 43.7,
      # shen-jit-stlib, thorn-run (G2S-R5) and the kernel tree. Fixed-output fetches only.
      shenFor = p: import ./nix/shen-jit.nix { pkgs = p; };
      g2sToolchainSrc = [ ./checks/check-g2s-toolchain.sh ];
      g2sThornSrc = [ ./checks/check-g2s-thorn.sh ];
      # G2S-03c: the DML / page-query / respond-header mutants of the Shen kernel extension, applied
      # by g2s-kx.rkt --suite mutants like the G2S-03 ones (so in g2sKxMutants, which g2s and kir take).
      g2sKxMutants03c = map (m: ./checks/mutants + "/${m}.patch") [ "KX-3" "KX-4" "KX-5" "KX-6" "KX-7" "KX-8" "KX-9" "KX-10" "KX-11" "KX-12" "KX-13" "KX-14" ];
      # G2S-03: the Shen kernel, the KX corpus and its runner. g2s-kx.rkt applies the mutant patches
      # below to a scratch copy (lang/, compiler/, checks/), so each must be in this fileset.
      g2sKxMutants = g2sKxMutants03c ++ g2sKxMutants03b ++ map (m: ./checks/mutants + "/${m}.patch")
        [ "KX-1" "KX-2" "EM-LP1" "SG-1" "DF-1" "SM-0" "TXT-1" "PR-1" "KS-1" "KS-2"
          # G2S-04a: G-READ mutants (RD-1/3/7 on dsl-read.rkt, RD-2 on sir.shen; suite gread) and the
          # shen-bridge mapping mutants (SB-1..3; suite bridge)
          "RD-1" "RD-2" "RD-3" "RD-7" "SB-1" "SB-2" "SB-3"
          # G2S-04b: dsl-read's typed core (RD-4 coverage, RD-5 call cycle, DV-1 K-IR availability; suite core)
          "RD-4" "RD-5" "DV-1"
          # G2S-05: L0 (suite l0): sir-eval's le as k.lt, number-parsed frames, the typed core's dropped
          # conjunct. SM-0 is reused against l0; M1 (kir-interp) is in g2sKxSrc below.
          "SM-1" "SM-0F" "EL-1"
          # G2S-04c: the ledger in the DSL (suite ledger): a one-token guard edit in specs/ledger.g2s.shen
          "LG-1"
          # G2S-04c ruling, condition 2 (suite ledger): flag's (max 1) as (max 2), red on the erased sig
          "LG-2"
          # G2S-06′a: L2 (suite l2: q.shen's Kleene or, the counter rolled back, contains(NULL) as F; the
          # reverse QM-00 on q-interp.rkt) and DX (suite dx: the defn macro's native add as k.sub)
          "SM-3" "SM-4" "SM-5" "QM-00" "DX-1"
          # G2S-06′b: L2 over the pagination and aggregate corpora (suite l2: the keyset NULL-tail step flipped)
          "SM-K1"
          # G2S-07: L3 (suite l3: op.shen's NULL lock answer read as acquired; op-elab's op tx continued
          # past its commit, so a post-commit emit comes first)
          "SM-6" "EL-3"
          # G2S-08′: X2 (suite inv: inv-x1's query elaboration drops q-max-pseq-visible's state conjunct)
          # and X3 (suite l3: implies read as and, in inv-x1's claim reading and in inv.shen's)
          "INV-M1" "INV-M2" "INV-S1"
          # G2S-08′ review: X1-OP (suite x1op: run-op's response without the rollback, its INSERT without
          # the tenant-param unique index, its identity counter not advanced)
          "INV-M6" "INV-M7" "INV-M8"
          # G2S-05b: L1 (suite l1: SM-1 above is also killed there; EL-2, kir-rules enum codes in string
          # order, turns its K-IR leg red; l1noop is the suite's no-op canary, which must NOT be killed)
          "EL-2" "l1noop" ];
      # G2S-03b stage b-kir: suite kir's mutants (g2s-decl permissive/strict, kir-sig oracle side).
      # G2-29: the EM must-fail suite (effect-sig.rkt, protocol-rules.rkt), run by kir through
      # checks/check-em-mutants.sh; emnoop is its no-op canary. EM-LP1-rkt is the Racket side of
      # EM-LP1 (checks/mutants/EM-LP1.patch is the Shen side, in g2sKxMutants).
      emMutants = map (m: ./checks/mutants + "/${m}.patch")
        [ "EM-01" "EM-02" "EM-03" "EM-04" "EM-05" "EM-06" "EM-07" "EM-08" "EM-09" "EM-10" "EM-LP1-rkt" "emnoop"
          # G2-34: op-elab's mutants, killed by its unit tests in the same suite.
          "QM-48" "EM-03op" "OE-SLOT1" "OE-DRY1" "QM-19op"
          # G2S-07: the phase-index twin, op-elab side (DSL-KERNEL K8: only fail/abort/rollback-to at (err D))
          "OE-ERR1"
          # G2S-07: the K-IR emit-token <-> request-slot link (effect-sig.rkt, through kir-verify; RATIFY W5)
          "SL-1" ];
      g2sKxMutants03b = map (m: ./checks/mutants + "/${m}.patch") [ "KIR-1" "KIR-2" "KIR-3"
        # G2S-03b stage b-q: suite q's mutants (forms.shen ON scope, select names, duplicate params;
        # QM-28, the q-rules oracle side, is also check-q-mutants.sh's)
        "QX-1" "QX-2" "QX-3" "QM-28"
        # G2S-03b stage b-eff: suite eff's mutants (terms.shen post-commit emit, permissive and strict;
        # EM-LP1-rkt, the protocol-rules oracle side, is also check-em-mutants.sh's)
        "EFX-1" "EFX-2" "EM-LP1-rkt"
        # G2S-03b stage b-op: suite op's mutants (terms.shen let-port phase in a tx, permissive; the
        # rollback-to rule at (err D), strict; EM-03op, the op-elab oracle side, is also
        # check-em-mutants.sh's)
        "OPX-1" "OPX-2" "EM-03op"
        # G2S-07: k-dry-no-outer (RATIFY W5 option (a)): forms.shen types the dry leg only under (outer-tx)
        "OPX-3"
        # G2S-07: the phase-index twin, op-elab side (also check-em-mutants.sh's)
        "OE-ERR1" ];
      # G2S-11: the synthetic C7 module specs/c7-shaped.g2s.shen (spec-source), typed and linted by
      # g2s-kx.rkt --suite doc with the controls in lang/shen/kx/doc/ (inside ./lang).
      # G2S-03b stage b-kir: suite kir parses each twin's JSON with kir-sig (the verdict oracle) and
      # extracts kir-sig's rejection sites, so kir-sig.rkt and its one local require are in the fileset.
      g2sKxSrc = [
        ./lang
        (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "rkt") ./compiler/lang)
        ./compiler/kir-sig.rkt ./compiler/diagnostics.rkt
        ./specs/c7-shaped.g2s.shen
        # G2-19: g2s-decl.rkt's L4.2 judgments are q-import's (compiler/q-import.rkt, checked)
        ./compiler/q-import.rkt
        # G2S-04b: suite core compares dsl-read's typed core of lang/shen/kx/gread/ledger-core.g2s.shen
        # with kir-sig's parse of specs/ledger.json.
        ./specs/ledger.json
        # G2S-03b stage b-q: suite q checks each Q-IR twin with q-rules' check-query-policy (G2-20,
        # in-process) and extracts the rejection sites of q-rules and the typing functions of
        # q-core/q-interp/q-schema, so q-rules.rkt and its local requires are in the fileset.
        ./compiler/q-rules.rkt ./compiler/q-core.rkt ./compiler/q-interp.rkt ./compiler/q-dom.rkt
        ./compiler/q-schema.rkt ./compiler/store-schema.rkt ./compiler/sequent.rkt ./compiler/vc-scope.rkt
        # G2-24′: q-rules' keyset lemma reads q-render's keyset-pred, so q-render.rkt and its local
        # requires (coll-pg.rkt, the class table sql-classes.rktd) are in the fileset.
        ./compiler/q-render.rkt ./compiler/coll-pg.rkt ./compiler/sql-classes.rktd
        # G2S-03b stage b-eff: suite eff judges each twin with effect-sig (sir->ports,
        # check-port-records) and protocol-rules' check-protocol (G2-29, in-process) and extracts
        # their rejection sites; their local requires (kir-sig, diagnostics, sequent) are above.
        ./compiler/effect-sig.rkt ./compiler/protocol-rules.rkt
        # G2S-03b stage b-op: suite op judges each twin with op-elab (G2-34, in-process) and extracts
        # its rejection sites; op-elab.rkt is in the compiler/lang .rkt filter above and its local
        # requires (dsl-read, effect-sig, protocol-rules, diagnostics, q-rules) are above.
        # G2S-05: suite l0 runs checks/oracle.rkt (the K-IR oracle: `core`) on both JSON specs, checks
        # its corpora against the two golden pin files, runs compiler/lang/l0-kstep.rkt (in the .rkt
        # fileFilter above) and sir-eval (./lang) over specs/ledger.g2s.shen; the reverse-M1 control
        # applies checks/mutants/M1.patch to kir-interp.rkt.
        ./specs/ledger.g2s.shen ./checks/oracle.rkt
        ./checks/golden/ledger-v1.sha256 ./checks/golden/ledger-v2.sha256 ./checks/mutants/M1.patch
        # G2S-10: suite l4 compiles both JSON specs (`core`), builds the posix C worker (`posix`) and
        # erlc's the lowered module, each compared with sir-eval; M8 (lower-erl) is its Erlang-only control.
        ./checks/mutants/M8.patch
        # G2S-04c: suite ledger compares dsl-read's typed core of specs/ledger.g2s.shen with the K-IR v2
        # specs (sig, rows, clauses, compiled artefacts with specs/ledger-policy.rkt, in `core`) and runs
        # checks/oracle.rkt over the core against the golden pins.
        # G2S-06′a: suite l2 runs compiler/lang/l2-diff.rkt (in the .rkt fileFilter) over the q-oracle DB
        # (specs/q-schema.json, specs/queries.json, checks/q-oracle.rkt's seed and cases read as data) and
        # the NULL, contains, strict, lock and transaction corpora (q-interp under Q-conc, q-import for the
        # DML schemas, q-coll and its pinned tables for the codec keys); the L2 supplement and the pinned
        # skip list are under ./lang. Suite dx types specs/c7-shaped.g2s.shen and the KX prelude (./lang).
        ./specs/q-schema.json ./specs/queries.json ./checks/q-oracle.rkt
        ./checks/qstrict/schema.json ./checks/qstrict/corpus.json ./checks/qlock/corpus.json
        ./checks/qtx/schema.json ./checks/qtx/corpus.json
        ./compiler/q-coll.rkt ./compiler/collation
        # G2S-06′b: suite l2 also reads the pagination (checks/qpage) and aggregate (checks/qagg) corpora.
        # G2S-07: suite l3 runs compiler/lang/l3-loop.rkt (in the .rkt fileFilter; it requires l2-diff,
        # q-interp, q-dom, q-coll, dsl-read, op-elab and g2s-decl, all above) over specs/c7-shaped.g2s.shen
        # with its fixture, the vendored fg-f4 traces and the pinned skips under ./lang (lang/shen/kx/l3,
        # and lang/shen/kx/l2's C7 schema and Q-IR twins), and sir-eval's ops (lang/shen/sir-eval/op.shen).
        # G2S-08′: suite inv runs compiler/lang/inv-x1.rkt (in the .rkt fileFilter), which cites legacy
        # rows through compiler/legacy-cite.rkt and audits the tenant dumps (lang/shen/kx/inv/) through
        # compiler/legacy.rkt and its local require codec-ref.rkt; suite l3 also loads
        # lang/shen/sir-eval/inv.shen (X3).
        ./compiler/legacy.rkt ./compiler/legacy-cite.rkt ./compiler/codec-ref.rkt
        # G2S-05b: suite l1 reads the L1 fixture's two spellings, specs/typed-rp.g2s.shen and
        # checks/mutant-build.rkt shape-spec typed-rp (whose requires are in `core`), and runs
        # compiler/lang/l1-kstep.rkt (in the .rkt fileFilter) and sir-eval (./lang); dsl-read's typed
        # machines load effect-sig.rkt (above) for a machine's (ports ...).
        ./specs/typed-rp.g2s.shen ./checks/mutant-build.rkt
      ] ++ core ++ posix ++ ledgerK2 ++ qnull ++ qcoll ++ qpage ++ qagg ++ g2sKxMutants;
    in {
      packages = each (system: let p = nixpkgs.legacyPackages.${system}; in {
        # G2S-00: nix build .#shen -> bin/{shen-jit,shen-jit-stlib,thorn-run}, share/shen/kernel.
        shen = shenFor p;
        checkout = p.runCommand "checkout-css" (env p) ''
          cd ${source layout}
          mkdir -p $out
          racket compiler/layout.rkt specs/checkout.json $out/checkout.css
        '';
        queries = p.runCommand "verified-queries" (env p) ''
          cd ${source qcore}
          mkdir -p $out
          racket compiler/q-compiler.rkt specs/q-schema.json specs/queries.json $out
        '';
        docs = p.runCommand "ledger-docs" { nativeBuildInputs = [ p.racket ]; } ''
          cd ${source docsSrc}
          racket docs/build.rkt $out
        '';
        default = p.runCommandCC "ledger-worker" (env p) ''
          work=$PWD
          cd ${source (core ++ posix)}
          racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$work" specs/ledger-policy.rkt
          mkdir -p $out/bin
          cc -std=c99 -Os -I"$work" -Iworker worker/worker_app.c worker/platform_posix.c -o $out/bin/ledger-worker
          strip $out/bin/ledger-worker
        '';
      } // nixpkgs.lib.optionalAttrs (p.stdenv.hostPlatform.isLinux && p ? solo5) {
        ledger-solo5 = p.runCommandCC "ledger-solo5" {
          PLTCOLLECTS = "${rosette}:";
          nativeBuildInputs = [ p.racket p.z3 p.solo5 ];
        } ''
          work=$PWD
          cd ${source (core ++ solo5 ++ [ ./worker/solo5-manifest.json ./worker/solo5-run.sh ])}
          racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$work" specs/ledger-policy.rkt
          tool="${p.stdenv.hostPlatform.parsed.cpu.name}-solo5-none-static"
          solo5-elftool gen-manifest worker/solo5-manifest.json "$work/manifest.c"
          "$tool-cc" -std=c99 -Wall -Wextra -Werror -Os -I"$work" -Iworker -c worker/worker_app.c -o "$work/worker.o"
          "$tool-cc" -std=c99 -Wall -Wextra -Werror -Os -I"$work" -Iworker -c worker/platform_solo5.c -o "$work/platform.o"
          "$tool-cc" -c "$work/manifest.c" -o "$work/manifest.o"
          mkdir -p $out/bin $out/share
          "$tool-ld" -z solo5-abi=hvt "$work/manifest.o" "$work/worker.o" "$work/platform.o" -o "$out/share/ledger.hvt"
          "$tool-ld" -z solo5-abi=spt "$work/manifest.o" "$work/worker.o" "$work/platform.o" -o "$out/share/ledger.spt"
          cp worker/solo5-manifest.json "$out/share/manifest.json"
          cp worker/solo5-run.sh "$out/bin/solo5-run"
        '';
      });
      checks = each (system: let
        p = nixpkgs.legacyPackages.${system};
        # G2S-00: the Shen toolchain checks. No racket/z3: they run only the pinned toolchain.
        g2sCheck = name: files: cmd: p.runCommand name { SHEN_PKG = shenFor p; } ''
          cd ${source files}
          ${cmd}
          touch $out
        '';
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
        # K-IR ledger-path unit tests only (G1-01). Green at G0, unlike `compiler`,
        # which is red on the Q-IR modules. New K-IR test modules and lint scripts
        # are appended to this command in the same commit that adds them.
        # G1-05: the binding-time lint of kir-interp.rkt runs here too (its
        # interpreter differentials against eval-core were retired with eval-core
        # at G1-12; the G1-03 oracle goldens and the DST digest guard drift since).
        # G1-07: kir-verify's unit tests (test-only fixture, neutral names).
        # G1-09: the partial evaluator's unit tests and its 10k-corpus differential
        # on the shipped specs (test-only fixture, bound to the oracle goldens).
        # G1-10: translation validation's unit tests (M5/M6 hooks, neutral names) and
        # the shipped-spec fixture (compile-ledger: stdout empty, C/Erlang = the
        # lowerings of the .rir residuals, .rir and evidence/ artifacts). checks/tv-time.rkt is the
        # check owner's timing harness; it is in the fileset but run by no check.
        # G1-11b: lower-erl's unit tests (neutral names) and the shipped-spec
        # fixture (pe/<module>.erl = lower-erl of the .rir step, pinned clause heads,
        # deterministic). erlc -Werror and the pe oracle replay run in `ledger`.
        # G1-11a: the emitters' unit tests (lower, lower-c, abi), the emitter purity
        # check, and the C fixture (compile-ledger on the shipped specs; builds
        # worker_app.c with cc -Werror/UBSan, nm, corpus run).
        # G1-12 (cutover): the residual is the only backend; no new modules.
        # G1-13: the purity check (now also module->imports and the emitters'
        # import closure) and the binding-time lint also run through their CLIs.
        # G1-14 (flat-word ABI): no new modules; abi.rkt, lower-erl.rkt, kir-sig.rkt
        # and the fixtures above carry the new pins.
        # G1-15: checks/tcb-report.sh (TCB report and module classification gate).
        # It sees every .rkt under compiler/ (fileFilter), so a tracked module that
        # is not classified as trusted, support, untrusted or out turns kir red.
        # It runs first, so the classification gate fails in seconds.
        # One command per line: the builder's errexit does not stop on a failed
        # non-final element of an `a && b` list, so an && chain here let
        # `touch $out` run after tcb-report.sh or raco test failed (G1-15 control C1).
        # G2-07: compiler/spec-compat.rkt (untrusted, reject-only check of the
        # deprecated top-level `accounts` alias, called by kir-verify) and its tests.
        # G2-09: the rules module is now compiler/kir-rules.rkt (support; now also a
        # purity target by the kir-*.rkt pattern); the header is kir_abi.h and the
        # compiler CLI requires --module. No new modules.
        # G2-08: the purity denylist is derived from the names declared in every
        # specs/*.json (fileFilter, so a spec the sandbox does not see cannot
        # silently shrink it; the check also requires ledger, ledger-v2, q-schema
        # and queries), minus checks/purity-reserved-vocab.txt;
        # checks/purity-fixture-state.json is its unit tests' `state` fixture.
        # G2-03: compiler/residual-eval.rkt (trusted: the residual semantics eval-res,
        # split out of residual.rkt so the emitters' import closure is syntax only).
        # G2-04 (tier-1 TCB cuts): compiler/kir-compile.rkt (trusted: the pipeline
        # split out of compiler.rkt, now the untrusted CLI driver),
        # compiler/obligations-report.rkt (untrusted evidence formatting, out of
        # kir-tv.rkt), compiler/test-fixtures/residual-reader.rkt (the residual
        # reader, test-only, out of residual.rkt); compiler/core.rkt is folded
        # into kir-verify.rkt and deleted. All three are in `core`: raco make
        # compiles test submodules, which require the reader fixture.
        # G2-38: compiler/lower-erl.rkt is classed `checked` in tcb-report.sh; its
        # named differential (checks/check-ledger.sh, run by `ledger`) and mutant
        # (checks/mutants/M8.patch, run by `g1-mutants`) are in this fileset so the
        # classification gate's existence test sees them (§0.5). kir runs neither.
        # G2-11: compiler/harness-gen.rkt (untrusted; writes the DST harness header
        # kir_dst.h from specs/ledger.harness.json) and its tests, which read the sidecar.
        # G2-37: compiler/kir-contracts.rkt (support: the contract obligation
        # plugin and the signature's contract rules, moved verbatim out of
        # kir-verify.rkt and kir-sig.rkt; kir-verify calls both) and its unit
        # tests; in `core` because kir-verify requires it.
        # G2S-06a′ (G2S-R2): every .shen and .rktd file anywhere in the tree
        # (fileFilter over the flake root), so tcb-report's repo-wide
        # classification gate sees each tracked one; an unclassified file, e.g.
        # a stray checks/zz.shen, turns kir red. None is tracked at landing.
        # G2S-00: nix/shen-jit.nix, nix/thorn-run.sh and the two g2s check scripts are classified
        # `untrusted` in tcb-report.sh; they are in this fileset only for its existence test. kir
        # runs none of them (checks.g2s-toolchain and checks.g2s-thorn do).
        # G2S-01: the construct table lang/g2s-constructs.rktd (already in the
        # .rktd fileFilter), its support modules under compiler/lang/ (in the .rkt
        # fileFilter) and the CV-1 mutant checks/mutants/CV-1.patch, the table's
        # tcb-report mutant, applied by g2s-coverage.rkt's tests to a scratch copy.
        # The coverage CLI exits 1 when coverage is red; the generator then runs
        # twice in separate processes and the outputs must be byte-identical.
        # G2S-02: compiler/lang/g2s-lint.rkt (support; in the .rkt fileFilter), the byte-level,
        # grammar-directed lint of *.g2s.shen modules. Its test submodule carries the must-fail
        # snippet per ban, the allowed-form corpus and the DSL-KERNEL K12 excerpt as here-strings
        # (no .shen file lands), so raco test above is its only kir step.
        # G2-22a: the collation tables compiler/collation/*.tbl, checks/coll-axioms.rkt,
        # checks/extract-collation.sh and checks/check-coll-axioms.sh are classified in
        # tcb-report.sh (q-coll.rkt is in the .rkt fileFilter); they are in this fileset only for
        # its existence test. kir runs none of them (checks.coll-axioms does).
        # G2S-11: specs/c7-shaped.g2s.shen (spec-source) and lang/shen/kx/doc/{c5-list.g2s.shen,
        # controls.rktd} (out) are in the .shen/.rktd fileFilter above and classified in tcb-report.sh;
        # g2s-decl.rkt (L4.2 under the M1a column provision) and g2s-kx.rkt (--module, suite doc) keep
        # their raco entries. The Shen legs run in checks.g2s.
        # G2-06b: checks/check-q-single-semantics.sh (G2-05's QM-18 gate) is classified
        # `untrusted` in tcb-report.sh; it is here only for that existence test (query runs it).
        # G2S-04a: compiler/lang/dsl-read.rkt (checked) and compiler/lang/shen-bridge.rkt (untrusted)
        # are in the .rkt fileFilter and the raco list; lang/shen/kernel/sir.shen (checked) and
        # lang/shen/kx/gread/edge.g2s.shen (out) are in the .shen fileFilter; RD-1/2/3/7 and SB-1/2/3
        # are in g2sKxMutants. G-READ and the live SB runs are checks.g2s's (suites gread, bridge).
        # G2-19: compiler/q-import.rkt (checked; in the .rkt fileFilter) and its unit tests, with the
        # fixture compiler/test-fixtures/q-import-schema.json; the differential checks/check-q-import.sh,
        # its harness and the QI-1 mutant are listed for tcb-report's existence test (qImport). kir
        # runs none of them (checks.db-sandbox does).
        # G2-27: checks/q-ni-project.rkt (untrusted) and its three fixtures (out) are classified in
        # tcb-report.sh and listed here (qNiProject) for its existence test only; query runs them.
        # G2S-04b: dsl-read.rkt's S-IR -> typed core (raco list unchanged: dsl-read, g2s-kx);
        # lang/shen/kx/gread/ledger-core.g2s.shen (out) is in the .shen fileFilter; RD-4/RD-5/DV-1
        # are in g2sKxMutants; suite core (and those mutants) run in checks.g2s.
        # G2-29: compiler/effect-sig.rkt (support; in `core`, kir-verify calls it) and its unit tests,
        # compiler/test-fixtures/effect-sig-test.rkt (its kir-verify and dsl-read leg) with the sample
        # compiler/test-fixtures/ports-sample.json (the .g2s.shen twin is in the .shen fileFilter);
        # checks/check-em-mutants.sh runs the EM suite (emMutants) after the raco tests.
        # G2-34: compiler/lang/op-elab.rkt (support; the op elaborator and its judgments, in the .rkt
        # fileFilter) joins the raco list; its tests read specs/c7-shaped.g2s.shen (.shen fileFilter) and
        # catch QM-48, EM-03op, OE-SLOT1, OE-DRY1 and QM-19op in check-em-mutants.sh (emMutants).
        # G2-15: compiler/kir-erase-check.rkt (trusted; in `core`, which every K-IR check
        # loads, with codec-ref.rkt, which the elaborator requires) and the type
        # elaborator's tests in compiler/kir-rules.rkt (support) join the raco list.
        # G2S-05: lang/shen/sir-eval/machine.shen (checked) and specs/ledger.g2s.shen (spec-source) are in the
        # .shen fileFilter; compiler/lang/l0-kstep.rkt (untrusted) is in the .rkt fileFilter and the raco
        # list; SM-1 (machine.shen's row mutant), SM-0F and EL-1 are in g2sKxMutants. L0 runs in checks.g2s.
        # G2S-05b: specs/typed-rp.g2s.shen (spec-source) is in the .shen fileFilter; compiler/lang/
        # l1-kstep.rkt (untrusted) is in the .rkt fileFilter and the raco list; EL-2 and l1noop are in
        # g2sKxMutants. L1 runs in checks.g2s.
        # G2S-06′a: lang/shen/sir-eval/q.shen (checked) and lang/shen/kx/l2/skips.rktd (out) are in the
        # .shen/.rktd fileFilter; compiler/lang/l2-diff.rkt (untrusted) is in the .rkt fileFilter and the
        # raco list; SM-3 (q.shen's row mutant), SM-4, SM-5, QM-00 and DX-1 are in g2sKxMutants. L2 and DX
        # run in checks.g2s. G2S-06′b: SM-K1 (q.shen's keyset NULL-tail step) joins g2sKxMutants.
        # G2S-07: lang/shen/sir-eval/op.shen (checked) and lang/shen/kx/l3/skips.rktd (out) are in the
        # .shen/.rktd fileFilter; compiler/lang/l3-loop.rkt (untrusted) is in the .rkt fileFilter and the
        # raco list (it reads its fixture only when run); SM-6 and EL-3 are in g2sKxMutants, OE-ERR1 and
        # SL-1 in emMutants (OE-ERR1 also in g2sKxMutants03b, with OPX-3). L3 runs in checks.g2s.
        # G2S-08′: compiler/lang/inv-x1.rkt (checked) is in the .rkt fileFilter and the raco list (its unit
        # tests run here); lang/shen/sir-eval/inv.shen (checked) and lang/shen/kx/inv/*.rktd (out) are in
        # the .shen/.rktd fileFilter; INV-M1, INV-M2, INV-S1 and INV-M6..M8 are in g2sKxMutants. X1, X2,
        # X3, X1-OP and the replay run in checks.g2s (suites inv, l3 and x1op).
        kir = check "kir-check" (core ++ posix ++ qImport ++ qNiProject ++ qnull ++ qcoll ++ qpage ++ qagg ++ [
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "rkt") ./compiler)
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "shen" || f.hasExt "rktd") ./.)
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "json") ./specs)
          ./checks/purity-reserved-vocab.txt ./checks/purity-fixture-state.json
          ./checks/tcb-report.sh ./checks/mutant-build.rkt
          ./checks/check-ledger.sh ./checks/mutants/M8.patch
          ./checks/check-kir-lint.rkt
          ./checks/mutants/CV-1.patch
          ./checks/check-codec.sh ./checks/codec-diff.rkt ./checks/mutants/QM-46.patch
          # G2-21′: q-render's differential and mutant, and the round-trip harness (classified untrusted),
          # for tcb-report's existence test only (postgres runs them).
          ./checks/check-postgres.sh ./checks/mutants/QM-10p.patch ./checks/pg-typed-diff.rkt ./checks/lib-s0-pg.sh
          # G2-28′: compiler/legacy.rkt (checked; differential postgres, mutant QM-12) is in the .rkt
          # fileFilter and the raco list (its tests read the contract and the q-import fixture); its
          # harness (untrusted), contract and seed (out) and QM-12 are here for tcb-report's existence test.
          ./checks/legacy-audit.rkt ./checks/legacy/contract.json ./checks/legacy/seed.tsv ./checks/mutants/QM-12.patch
          # G2-35′: compiler/legacy-cite.rkt (checked; differential postgres Part C, mutant LR-M3) is in
          # the .rkt fileFilter and the raco list (its tests read the contract and the q-import fixture);
          # its harness (untrusted) and fixtures (out) are here for tcb-report's existence test.
          ./checks/legacy-cite-diff.rkt ./checks/legacy/classify.json ./checks/legacy/obligations.json
          ./checks/mutants/LR-M3.patch
          # G2-23′: sql-classes.rktd's mutant (its differential is check-postgres.sh), and the strict
          # corpus with its harness (classified untrusted / out), for the same test.
          ./checks/mutants/SC-1.patch ./checks/qstrict.rkt ./checks/qstrict/schema.json ./checks/qstrict/corpus.json
          # G2-40′: the lock corpus (classified out; its harness is qstrict.rkt lock-render).
          ./checks/qlock/corpus.json
          # G2-22b′: coll-pg's mutant and the collation legs' harness and driver (classified untrusted),
          # for tcb-report's existence test only (postgres runs them).
          ./checks/mutants/CP-1.patch ./checks/pg-coll-diff.rkt ./checks/check-pg-coll.sh
          # G2-24′: the pagination legs' harness and driver (classified untrusted), for the same test.
          ./checks/qpage.rkt ./checks/check-pg-page.sh
          # G2-39′: the transaction corpus (classified out), for the same test.
          ./checks/qtx/schema.json ./checks/qtx/corpus.json
          # G2-25′: the aggregate legs' driver (classified untrusted), for the same test.
          ./checks/check-pg-agg.sh
          # G2S-08′: compiler/lang/inv-x1.rkt's unit tests read the C7 Q-IR twins (X2), the L3 fixture's
          # keys and its DML schema (the schema facts and the legacy audit schema).
          ./lang/shen/kx/l2/c7-queries.json ./lang/shen/kx/l3/c7-l3.json ./lang/shen/kx/l3/c7-dschema.json
        ] ++ g2sKxMutants ++ emMutants ++ [
          ./checks/check-em-mutants.sh ./compiler/test-fixtures/ports-sample.json
          ./compiler/test-fixtures/kir-verify-test.rkt ./compiler/test-fixtures/pe-differential.rkt
          ./checks/golden/ledger-v1.sha256 ./checks/golden/ledger-v2.sha256
          ./compiler/test-fixtures/tv-test.rkt ./checks/tv-time.rkt
          ./compiler/test-fixtures/erl-lower-test.rkt
          ./checks/check-emitter-purity.rkt ./compiler/test-fixtures/pe-c-test.rkt
          ./specs/ledger.harness.json
          ./nix/shen-jit.nix ./nix/thorn-run.sh ./checks/check-g2s-toolchain.sh ./checks/check-g2s-thorn.sh
          ./checks/check-q-single-semantics.sh
          ./compiler/collation ./checks/coll-axioms.rkt ./checks/extract-collation.sh ./checks/check-coll-axioms.sh
        ]) [] []
          ''
            sh checks/tcb-report.sh
            # Speed (2026-12-13): compile once, in parallel, into a scratch root (the trailing ':' keeps
            # racket's installed roots), then run the same test modules in parallel.
            export PLTCOMPILEDROOTS="$TMPDIR/zo:"
            raco make -j "''${NIX_BUILD_CORES:-4}" compiler/sequent.rkt compiler/compiler.rkt compiler/kir-compile.rkt compiler/obligations-report.rkt compiler/protocol-rules.rkt compiler/residual.rkt compiler/residual-eval.rkt compiler/test-fixtures/residual-reader.rkt compiler/kir-sig.rkt compiler/spec-compat.rkt compiler/test-fixtures/legacy-signature.rkt compiler/prims.rkt compiler/kir-interp.rkt compiler/kir-dom.rkt compiler/kir-verify.rkt compiler/kir-contracts.rkt compiler/kir-erase-check.rkt compiler/kir-rules.rkt compiler/test-fixtures/kir-verify-test.rkt checks/check-kir-lint.rkt compiler/kir-pe.rkt compiler/test-fixtures/pe-differential.rkt compiler/kir-tv.rkt compiler/test-fixtures/tv-test.rkt compiler/lower-erl.rkt compiler/test-fixtures/erl-lower-test.rkt compiler/lower.rkt compiler/lower-c.rkt compiler/abi.rkt checks/check-emitter-purity.rkt compiler/test-fixtures/pe-c-test.rkt compiler/harness-gen.rkt compiler/lang/g2s-table.rkt compiler/lang/g2s-coverage.rkt compiler/lang/g2s-gen.rkt compiler/lang/g2s-decl.rkt compiler/lang/kernel-sound.rkt compiler/lang/g2s-kx.rkt compiler/lang/g2s-lint.rkt compiler/lang/dsl-read.rkt compiler/lang/shen-bridge.rkt compiler/lang/l0-kstep.rkt compiler/lang/l1-kstep.rkt compiler/lang/l2-diff.rkt compiler/lang/l3-loop.rkt compiler/q-import.rkt compiler/effect-sig.rkt compiler/test-fixtures/effect-sig-test.rkt compiler/legacy.rkt compiler/legacy-cite.rkt compiler/lang/op-elab.rkt compiler/lang/inv-x1.rkt
            raco test -j "''${NIX_BUILD_CORES:-4}" compiler/sequent.rkt compiler/compiler.rkt compiler/kir-compile.rkt compiler/obligations-report.rkt compiler/protocol-rules.rkt compiler/residual.rkt compiler/residual-eval.rkt compiler/test-fixtures/residual-reader.rkt compiler/kir-sig.rkt compiler/spec-compat.rkt compiler/test-fixtures/legacy-signature.rkt compiler/prims.rkt compiler/kir-interp.rkt compiler/kir-dom.rkt compiler/kir-verify.rkt compiler/kir-contracts.rkt compiler/kir-erase-check.rkt compiler/kir-rules.rkt compiler/test-fixtures/kir-verify-test.rkt checks/check-kir-lint.rkt compiler/kir-pe.rkt compiler/test-fixtures/pe-differential.rkt compiler/kir-tv.rkt compiler/test-fixtures/tv-test.rkt compiler/lower-erl.rkt compiler/test-fixtures/erl-lower-test.rkt compiler/lower.rkt compiler/lower-c.rkt compiler/abi.rkt checks/check-emitter-purity.rkt compiler/test-fixtures/pe-c-test.rkt compiler/harness-gen.rkt compiler/lang/g2s-table.rkt compiler/lang/g2s-coverage.rkt compiler/lang/g2s-gen.rkt compiler/lang/g2s-decl.rkt compiler/lang/kernel-sound.rkt compiler/lang/g2s-kx.rkt compiler/lang/g2s-lint.rkt compiler/lang/dsl-read.rkt compiler/lang/shen-bridge.rkt compiler/lang/l0-kstep.rkt compiler/lang/l1-kstep.rkt compiler/lang/l2-diff.rkt compiler/lang/l3-loop.rkt compiler/q-import.rkt compiler/effect-sig.rkt compiler/test-fixtures/effect-sig-test.rkt compiler/legacy.rkt compiler/legacy-cite.rkt compiler/lang/op-elab.rkt compiler/lang/inv-x1.rkt
            racket checks/check-emitter-purity.rkt
            racket checks/check-kir-lint.rkt
            racket compiler/lang/g2s-coverage.rkt
            racket compiler/lang/g2s-gen.rkt "$TMPDIR/g2s-gen-1"
            racket compiler/lang/g2s-gen.rkt "$TMPDIR/g2s-gen-2"
            diff -r "$TMPDIR/g2s-gen-1" "$TMPDIR/g2s-gen-2"
            sh checks/check-em-mutants.sh
          '';
        # G1-13 must-fail suite (G1-DESIGN 11.3/11.4, Critic S1/S5): every mutant
        # in checks/mutants/ is killed by every listed catcher, the noop patch is
        # not, and the alpha-rename, shape-variant, determinism, purity and lint
        # controls pass. See checks/check-interp-mutants.sh.
        # G1-14: the width control (checks/check-abi-width.sh: a 5-cell spec through
        # the unedited POSIX, Solo5-mock and DST platforms) and its W1 control.
        # G2-08: the purity2 control (P2 and the `state` fixture spec) and the
        # spec-derived denylist's inputs (every specs/*.json, the reserved vocabulary).
        # G2-11: the DST builds generate kir_dst.h with compiler/harness-gen.rkt.
        # G2-14: KM-13 (TV2 back to add/sub, kir-tv) and KM-14 (strict `if` arms,
        # kir-interp), each killed by its unit fixture (tv-test.rkt, kir-verify-test.rkt,
        # both already classified and in kir's raco list) run in the patched tree.
        # G2-15: KM-11, KM-12, KM-17 and KM-18 (the type elaborator, kir-rules.rkt), each
        # killed by its unit fixture (kir-rules.rkt tests, kir-verify-test.rkt); the shape
        # control adds a typed spec (record, option, enum, patch, text, time leaves).
        # G2-17: KM-16 (a map insert without the capacity obligation, kir-rules.rkt),
        # killed by its kir-verify-test.rkt fixture.
        # G2-18: M1 is also killed by the goldens through specs/ledger.k2.json and
        # ledger-v2.k2.json; the shape control adds 1k2/3k2 and the width control the
        # .k2-style 5-cell specs (both in the specs/*.json fileFilter).
        # G2-16: KM-15 (O/E words appended when undeclared, kir-sig), killed by the
        # ledger goldens and the abi-width header; the typed shape spec adds outputs
        # and request slots.
        g1-mutants = check "g1-mutants-check" (core ++ rollout ++ posix ++ solo5 ++ runtime ++ [
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "json") ./specs)
          ./checks/purity-reserved-vocab.txt ./checks/purity-fixture-state.json ./checks/mutants/P2.patch
          ./compiler/harness-gen.rkt ./specs/ledger.harness.json
          ./worker/platform_dst.c ./checks/solo5-mock.c ./checks/check-abi-width.sh ./checks/mutants/W1.patch
          ./checks/check-interp-mutants.sh ./checks/mutant-build.rkt ./checks/oracle.rkt
          ./checks/check-ledger.sh ./checks/check-golden.sh ./checks/golden/SEMANTICS_VERSION
          ./checks/golden/ledger-v1.sha256 ./checks/golden/ledger-v2.sha256 ./checks/golden/dst.digest
          ./checks/check-emitter-purity.rkt ./checks/check-kir-lint.rkt
          ./checks/mutants/M1.patch ./checks/mutants/M2.patch ./checks/mutants/M3.patch
          ./checks/mutants/M4.patch ./checks/mutants/M5.patch ./checks/mutants/M6.patch
          ./checks/mutants/M7.patch ./checks/mutants/M8.patch ./checks/mutants/M9.patch
          ./checks/mutants/M10.patch ./checks/mutants/noop.patch
          ./checks/mutants/P1.patch ./checks/mutants/L1.patch
          ./checks/mutants/KM-13.patch ./checks/mutants/KM-14.patch
          ./checks/mutants/KM-11.patch ./checks/mutants/KM-12.patch ./checks/mutants/KM-17.patch ./checks/mutants/KM-18.patch
          ./checks/mutants/KM-16.patch
          ./checks/mutants/KM-15.patch
          ./compiler/test-fixtures/tv-test.rkt ./compiler/test-fixtures/kir-verify-test.rkt
        ]) [ p.beam27Packages.erlang ] [] "sh checks/check-interp-mutants.sh";
        # G2-04: compiler/kir-verify.rkt runs here for its concrete-tree? unit
        # tests (core.rkt's, before core.rkt was folded in), keeping the count.
        compiler = check "compiler-check" (core ++ rollout ++ layout ++ qcore ++ [ ./compiler/cegis.rkt ])
          [ p.maude ] [] "raco test compiler/sequent.rkt compiler/compiler.rkt compiler/kir-verify.rkt compiler/protocol-rules.rkt compiler/layout.rkt compiler/rollout-compiler.rkt compiler/cegis.rkt compiler/q-schema.rkt compiler/q-interp.rkt compiler/q-dom.rkt compiler/q-core.rkt compiler/q-render.rkt compiler/q-rules.rkt compiler/q-datalog.rkt compiler/q-compiler.rkt compiler/coll-pg.rkt";
        rollout = check "rollout-check" (rollout ++ [ ./checks/check-rollout.sh ./generated/rollout.maude ./generated/ledger_rollout.erl ])
          [ p.maude ] [] "sh checks/check-rollout.sh";
        layout = check "layout-check" (layout ++ [ ./checks/check-layout.sh ./checks/check-layout.rkt ]) [] [] "sh checks/check-layout.sh";
        # G2-12: the mock's probe frames come from the harness sidecar's `probe`
        # block through compiler/harness-gen.rkt (kir_probe.h).
        solo5-abi = check "solo5-abi-check" (core ++ solo5 ++ [
          ./checks/check-solo5.sh ./checks/solo5-mock.c ./compiler/harness-gen.rkt ./specs/ledger.harness.json
        ]) [] [] "sh checks/check-solo5.sh";
        # G2-11: the event draws and the migration predicate come from the harness
        # sidecar through compiler/harness-gen.rkt (kir_dst.h).
        # G2-18: a second leg builds it from specs/ledger.k2.json and ledger-v2.k2.json.
        dst = check "dst-check" (core ++ rollout ++ native ++ ledgerK2 ++ [
          ./compiler/harness-gen.rkt ./specs/ledger.harness.json
          ./worker/platform_dst.c ./checks/check-dst.sh ./checks/check-native.sh
          ./checks/check-golden.sh ./checks/golden/dst.digest ./checks/golden/SEMANTICS_VERSION
        ]) [] [] "sh checks/check-dst.sh";
        # G2-18: check-ledger.sh compiles specs/ledger.k2.json and ledger-v2.k2.json
        # (artefacts compared with the originals') and runs the oracle on them (goldens).
        ledger = check "ledger-check" (core ++ rollout ++ posix ++ runtime ++ ledgerK2 ++ [
          ./compiler/store-schema.rkt ./generated/schema.sql
          ./checks/check-ledger.sh ./checks/check-native.sh ./checks/oracle.rkt
          ./checks/check-mutations.rkt ./checks/shadow-fault.c
          ./checks/ledger_store_check.erl ./checks/ledger_migration_check.erl
          ./checks/check-golden.sh ./checks/golden/SEMANTICS_VERSION
          ./checks/golden/ledger-v1.sha256 ./checks/golden/ledger-v2.sha256
        ]) [ p.beam27Packages.erlang ] [] "sh checks/check-ledger.sh";
        # G2-05: compiler/q-interp.rkt (the one Q-IR interpreter) and
        # compiler/q-dom.rkt (its Q-sym and Q-conc domains) are in `qcore`; their
        # unit tests run here (check-query.sh step 1) and in `compiler`. The QM-18
        # gate checks/check-q-single-semantics.sh runs first; it greps every .rkt
        # under compiler/ and checks/ (fileFilter, so a module the sandbox does
        # not see cannot hide a second evaluator; the gate also requires
        # q-interp.rkt, q-core.rkt and q-oracle.rkt).
        query = check "query-check" (qcore ++ core ++ layout ++ rollout ++ [
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "rkt") ./compiler)
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "rkt") ./checks)
          ./compiler/cegis.rkt ./checks/q-oracle.rkt ./checks/q_sqlite_runner.c ./checks/check-query.sh
          ./checks/check-q-single-semantics.sh
        ]) ([ p.maude p.pkg-config ] ++ sqliteDeps p) (sqliteDeps p) "sh checks/check-query.sh";
        # G2-05 Q-IR must-fail suite (G2-DESIGN §6, Critic C13): QM-00 (`and` as
        # `or` in q-interp.rkt) killed in both domains (q-compiler's Q-sym proofs
        # and the Q-conc oracle against the unmutated SQL on SQLite), QM-18 (the
        # old concrete evaluator re-added to q-core.rkt) killed by the
        # single-semantics gate, and the qnoop canary not killed. G2-27: QM-17 (the
        # non-interference key ignored for one table in q-core) killed by the
        # project-NI harness (property ni). G2-20 adds QM-01 (NOT U = T) and QM-02
        # (NOT IN ignores NULL members), killed on the NULL corpus in both domains,
        # and QM-27 / QM-28 (the no-zero-date-literal and derived-nullability is-null
        # bans), killed by the q-rules units. G2-21′ adds QM-29 (the no-int-slash judgment
        # disabled), killed by the q-rules units. G2-23′ adds QM-32 (no-div-in-dml disabled)
        # and QM-33 (unsigned-arith-proved disabled), killed by the q-rules units. G2-26′ adds
        # QM-16 (contains pads) and QM-34 (like-param-refined disabled), killed by the q-rules units.
        # See checks/check-q-mutants.sh.
        q-mutants = check "q-mutants-check" (qcore ++ [
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "rkt") ./compiler)
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "rkt") ./checks)
          ./checks/q-oracle.rkt ./checks/q_sqlite_runner.c
          ./checks/check-q-mutants.sh ./checks/check-q-single-semantics.sh
          ./checks/mutants/QM-00.patch ./checks/mutants/QM-18.patch ./checks/mutants/qnoop.patch
          ./checks/mutants/QM-17.patch
          ./checks/mutants/QM-01.patch ./checks/mutants/QM-02.patch ./checks/mutants/QM-27.patch ./checks/mutants/QM-28.patch
          ./checks/mutants/QM-29.patch
          ./checks/mutants/QM-32.patch ./checks/mutants/QM-33.patch
          # G2-22b′: QM-11p, QM-30, QM-31, CP-4, CP-5 (q-rules units) and CP-2 (the key-function gate).
          ./checks/mutants/QM-11p.patch ./checks/mutants/QM-30.patch ./checks/mutants/QM-31.patch ./checks/mutants/CP-4.patch
          ./checks/mutants/CP-5.patch
          ./checks/mutants/CP-2.patch
          # G2-26′: QM-16 (q-coll.rkt) and QM-34 (q-rules.rkt), killed by the q-rules units.
          ./checks/mutants/QM-16.patch ./checks/mutants/QM-34.patch
          # G2-24′: QM-13, QM-23, QM-26 (q-rules units).
          ./checks/mutants/QM-13.patch ./checks/mutants/QM-23.patch ./checks/mutants/QM-26.patch
          # G2-25′: QM-24 (fd-group) and QM-36 (enum-agg-order), q-rules units.
          ./checks/mutants/QM-24.patch ./checks/mutants/QM-36.patch
          # G2-34: QM-19 (err-cooccur, q-rules units).
          ./checks/mutants/QM-19.patch
        ]) ([ p.pkg-config ] ++ sqliteDeps p) (sqliteDeps p) "sh checks/check-q-mutants.sh";
        # G2-21′ (G2-DAG-PG row G2-21′): S0-pg set per session and asserted (a raw initdb session
        # must fail it), Q-conc == PostgreSQL 19 == SQLite on queries.json and the NULL corpus with
        # typed parameters, the typed round trip of the q-import fixture through q-render.rkt
        # (checked; this is its differential), and QM-10p (QM-10′) killed. G2-28′ adds Part L: the
        # legacy audits over checks/legacy/seed.tsv equal the labels, the schema-enforced leg, and
        # QM-12, QM-12b, LR-M killed. G2-23′: the strict corpus (checks/qstrict: PG's error class in
        # classes(S), equal post-state, savepoints around `continue` statements, 25P02 after a failing
        # one) and QM-06, QM-15, QM-40p, SC-1, PGA-1 killed. G2-40′: the lock corpus (checks/qlock:
        # `lock` as a session-level advisory lock with value semantics, two sessions) and QM-37p,
        # QM-38, QM-39p, LT-1, LK-X killed. See checks/check-postgres.sh.
        # G2-22b′: collation on PG (checks/check-pg-coll.sh): the total cross-check of coll-pg.rkt's
        # generated key functions (checked) against q-coll, no_ctl ordering, the collation corpus
        # Q-conc == PostgreSQL (raw), dup-key 23505 on <col>__k; CP-1, QM-03, QM-05, QM-44, CP-3 killed.
        # G2-26′: the corpus's `contains` cases and QM-16b (straddling weights) killed.
        # G2-24′ (checks/check-pg-page.sh): the 2002-row pagination corpus Q-conc == PostgreSQL == SQLite
        # as lists, enum and collated-key ordering (PG), the EXPLAIN pin explain-pg.txt; QM-07,
        # QM-20a-d, QM-35, QM-08p killed.
        # QM-38, QM-39p, LT-1, LK-X killed. G2-39′: the transaction corpus (checks/qtx: identity
        # draws, defaults, db_clock per statement, changed rows, update-dirty, two sessions under
        # READ COMMITTED) and QM-41, QM-42, QM-49, PGI-1 killed. See checks/check-postgres.sh.
        # G2-25′ (checks/check-pg-agg.sh): the aggregate corpus Q-conc == PostgreSQL == SQLite as bags,
        # and hand-rendered loose GROUP BYs refused by PostgreSQL with 42803 (their Q-IR twins: fd-group).
        postgres = check "postgres-check" (qcore ++ core ++ rollout ++ posix ++ runtime ++ [
          ./runtime/ledger_pg_port.erl ./runtime/pg_port.c
          ./checks/check-postgres.sh ./checks/q-oracle.rkt ./checks/q_pg_runner.c
          ./checks/q_sqlite_runner.c ./checks/ledger_pg_check.erl
          # G2-21′: S0-pg, the typed round trip's harness, and QM-10′ (applied with patch in a scratch copy).
          ./checks/lib-s0-pg.sh ./checks/pg-typed-diff.rkt ./checks/mutants/QM-10p.patch
          # G2-28′ (Part L): the legacy-row contract (compiler/legacy.rkt, checked; this is its
          # differential), its harness, contract and seed, and QM-12, QM-12b, LR-M (scratch copies).
          ./compiler/legacy.rkt ./checks/legacy-audit.rkt ./checks/legacy/contract.json ./checks/legacy/seed.tsv
          ./checks/mutants/QM-12.patch ./checks/mutants/QM-12b.patch ./checks/mutants/LR-M.patch
          # G2-35′ (Part C): the citation (compiler/legacy-cite.rkt, checked; legacy.rkt's classifier),
          # its harness and hand-labelled fixtures, and LR-M2, LR-M3, PGS-1 (scratch copies).
          ./compiler/legacy-cite.rkt ./checks/legacy-cite-diff.rkt ./checks/legacy/classify.json
          ./checks/legacy/obligations.json
          ./checks/mutants/LR-M2.patch ./checks/mutants/LR-M3.patch ./checks/mutants/PGS-1.patch
          # G2-23′: the strict corpus, its untrusted harness, and the row's must-fail controls.
          ./checks/qstrict.rkt ./checks/qstrict/schema.json ./checks/qstrict/corpus.json
          ./checks/mutants/QM-06.patch ./checks/mutants/QM-15.patch ./checks/mutants/QM-40p.patch
          ./checks/mutants/SC-1.patch ./checks/mutants/PGA-1.patch
          # G2-40′: the lock corpus (harness qstrict.rkt lock-render) and the row's must-fail controls.
          ./checks/qlock/corpus.json
          ./checks/mutants/QM-37p.patch ./checks/mutants/QM-38.patch ./checks/mutants/QM-39p.patch
          ./checks/mutants/LT-1.patch ./checks/mutants/LK-X.patch
          # G2-22b′: the collation legs (checks/check-pg-coll.sh, checks/pg-coll-diff.rkt) and their
          # mutants CP-1 (coll-pg.rkt), QM-03 (q-coll.rkt), QM-05 (q-render.rkt), QM-44 and CP-3 (q-interp.rkt).
          ./checks/check-pg-coll.sh ./checks/pg-coll-diff.rkt
          ./checks/mutants/CP-1.patch ./checks/mutants/QM-03.patch ./checks/mutants/QM-05.patch ./checks/mutants/QM-44.patch
          ./checks/mutants/CP-3.patch
          # G2-26′: QM-16b (q-render.rkt: contains over concatenated binary weights), killed by the corpus.
          ./checks/mutants/QM-16b.patch
          # G2-24′: the pagination legs (checks/check-pg-page.sh, checks/qpage.rkt), the pin
          # checks/golden/explain-pg.txt, and QM-07, QM-20a-d, QM-08p (q-render.rkt), QM-35 (q-dom.rkt).
          ./checks/check-pg-page.sh ./checks/qpage.rkt ./checks/golden/explain-pg.txt
          # G2-25′: the aggregate legs (checks/check-pg-agg.sh; corpus checks/qagg in qcore).
          ./checks/check-pg-agg.sh
          ./checks/mutants/QM-07.patch ./checks/mutants/QM-20a.patch ./checks/mutants/QM-20b.patch
          ./checks/mutants/QM-20c.patch ./checks/mutants/QM-20d.patch ./checks/mutants/QM-35.patch ./checks/mutants/QM-08p.patch
          # G2-39′: the transaction corpus and the row's must-fail controls.
          ./checks/qtx/schema.json ./checks/qtx/corpus.json
          ./checks/mutants/QM-41.patch ./checks/mutants/QM-42.patch ./checks/mutants/QM-49.patch
          ./checks/mutants/PGI-1.patch
        ]) ([ p.beam27Packages.erlang p.pkg-config p.patch ] ++ pgDeps p ++ sqliteDeps p)
           (pgDeps p ++ sqliteDeps p) "sh checks/check-postgres.sh";
        # G2-02: the sandboxes start from the cached pre-initialized data dirs.
        # G2-19: then the q-import differential, the QI-1 mutant and the QI-0900 control
        # (checks/check-q-import.sh) on a fresh MySQL sandbox from the same cached data dir.
        db-sandbox = check "db-sandbox-check" (dbSandbox ++ qImport ++ [ ./checks/check-db-sandbox.sh ./checks/lib-s0.sh ])
          (pgDeps p ++ mysqlDeps p ++ [ p.patch ]) [] ''
            export SPEC_FUT_PG_DATADIR=${pgDatadir p}
            export SPEC_FUT_MYSQL_DATADIR=${mysqlDatadir p}
            sh checks/check-db-sandbox.sh
            sh checks/check-q-import.sh
          '';
        # G2-30a (G2-DAG row G2-30a, Critic C9/C13): compiler/codec-ref.rkt, class `checked` in
        # tcb-report.sh (differential checks/check-codec.sh, mutant QM-46). The check runs its unit
        # tests, the php leg (PHP 8.2 over checks/codec/php-corpus.tsv, byte-equal with the recorded
        # php-fixtures.tsv and with the codec), the codec-attrs leg (MySQL 8.0.46 under S0: CHAR_LENGTH,
        # LENGTH, the trailing-space and max-code-point probes over checks/codec/text-corpus.tsv), the
        # codec-key leg (G2-30b: text-key = intern(q-coll key_c); key equality == MySQL `=` under the
        # column collation for every pair of checks/codec/key-corpus.tsv, plus the one-key-function
        # grep), and kills QM-46, QM-47, VT17-F2 and QM-22 (q-coll's unicode_ci key without rtrim). kir takes check-codec.sh, codec-diff.rkt (classified
        # untrusted) and QM-46.patch for the classification gate's existence test only.
        codec = check "codec-check" codecSrc (mysqlDeps p ++ [ (phpRef p) p.patch ]) [] ''
            export SPEC_FUT_MYSQL_DATADIR=${mysqlDatadir p}
            sh checks/check-codec.sh
          '';
        # G2-22a (G2-DAG row G2-22a; Critic C8, C20): q-coll's unit tests, the total axiom check
        # of the pinned collation tables (checks/coll-axioms.rkt), the pin
        # (checks/golden/collation.sha256), the re-extraction from the sandbox MySQL under S0
        # (byte-compare against the pin), and the must-fail QM-45 (one perturbed weight, killed
        # by the axiom check) with its no-op canary. See checks/check-coll-axioms.sh.
        coll-axioms = check "coll-axioms-check" (dbSandbox ++ [
          ./checks/lib-s0.sh ./checks/check-coll-axioms.sh ./checks/extract-collation.sh
          ./checks/coll-axioms.rkt ./compiler/q-coll.rkt ./compiler/collation
          ./checks/golden/collation.sha256
          ./checks/mutants/QM-45.patch ./checks/mutants/collnoop.patch
        ]) (mysqlDeps p) [] ''
            export SPEC_FUT_MYSQL_DATADIR=${mysqlDatadir p}
            sh checks/check-coll-axioms.sh
          '';
        docs = check "docs-check" (docsSrc ++ [ ./checks/check-docs.sh ])
          [] [] "sh checks/check-docs.sh";
        # G2S-00 (G2S-DAG row G2S-00): the pinned toolchain. g2s-toolchain asserts the kernel
        # (VERSION 43.7, stlib.kl = the seed manifest, THORN20 sha256), the seed (check-generated),
        # (version)/(port) and the 43.7 known behaviour (reader R1-R4, macro nesting M1, T1:
        # maxinferences does not bound THORN). g2s-thorn runs the `make test-thorn` equivalent twice
        # and thorn-run's verdict mapping (PROVED, UNKNOWN unproved/timeout, ERROR). See the scripts.
        g2s-toolchain = g2sCheck "g2s-toolchain-check" g2sToolchainSrc "sh checks/check-g2s-toolchain.sh";
        g2s-thorn = g2sCheck "g2s-thorn-check" g2sThornSrc "sh checks/check-g2s-thorn.sh";
        # G2S-03 (G2S-DAG row G2S-03): the pinned shen-jit (on PATH, (version) asserted 43.7) types
        # the KX corpus against its hand labels in both directions, types the closed K12 C7 excerpt
        # and records its inference count (<= maxinferences 3M), runs the int64/text/printer
        # differentials and kernel-sound (WF, in-T? obligations to depth 3 over the T-RANGE boundary
        # domain, KS-1), and kills KX-1, KX-2, EM-LP1, SG-1, DF-1, SM-0, TXT-1, PR-1, KS-1, KS-2.
        # The unit tests of the three new support modules run in kir (no Shen needed there).
        # G2S-11: suite doc lints specs/c7-shaped.g2s.shen and lang/shen/kx/doc/c5-list.g2s.shen
        # (G2S-02), types c7-shaped (PASS, inference count printed, <= 3M), requires each deviation's
        # replace target to occur exactly once in its op (K11), and requires each control of
        # lang/shen/kx/doc/controls.rktd (NL-1, Doc-1..4, SW-2, G5-AMB, G5-COL; G2-19: L42-1, L42-2) to be REJECTed by its
        # named definition (the Shen error tail of each is printed).
        # G2S-03b stage b-kir: suite kir (twins vs kir-sig verdicts, both directions; KIR-1..3 killed).
        # G2S-03b stage b-q: suite q (twins vs q-rules verdicts, both directions; QX-1..3, KX-1, KX-2
        # and QM-28 killed on suite q).
        # G2S-03b stage b-eff: suite eff (twins vs effect-sig and protocol-rules verdicts, both
        # directions; EM-LP1, EM-LP1-rkt, EFX-1 and EFX-2 killed on suite eff).
        # G2S-03b stage b-op: suite op (twins vs op-elab verdicts, both directions; OPX-1, OPX-2 and
        # EM-03op killed on suite op).
        # G2S-04a: suite gread (G-READ: dsl-read.rkt vs lang/shen/kernel/sir.shen, byte-equal S-IR over
        # every synthetic module, two runs, source sha256 and form counts printed, reader-pair size vs
        # the 2.5k trigger), suite bridge (SB-1..3 live through shen-bridge.rkt), and the mutants
        # RD-1/2/3/7 (gread) and SB-1/2/3 (bridge). Every Shen leg goes through shen-bridge.rkt (G2S-R1).
        # G2S-04b: suite core (dsl-read's typed core: the ledger fixture vs kir-sig's parse of
        # specs/ledger.json, every corpus defn covered or rejected, controls RD-4/RD-5/DV-1) and its
        # mutants RD-4/RD-5/DV-1.
        # G2S-05: suite l0 (L0: the golden-pinned ledger v1/v2 corpora; k-step over dsl-read's typed core
        # of specs/ledger.g2s.shen and sir-eval over its Shen-read S-IR, each byte-equal to
        # oracle-expected, the Shen leg twice) and its mutants SM-0, SM-0F, SM-1, EL-1 and the reverse M1,
        # each red on the leg it targets.
        # G2S-10: suite l4 (L4: sir-eval over specs/ledger.g2s.shen vs the lowered C worker and Erlang
        # module of ledger and ledger-v2 on the pinned input corpora, byte-equal) and its mutants M1 (both
        # worker legs red) and M8 (the Erlang leg red, the C leg equal). erlang is on PATH for it.
        # G2S-04c: suite ledger (dsl-read's typed core of specs/ledger.g2s.shen vs ledger.k2.json and
        # ledger-v2.k2.json: erased sig, rows, checked clauses, byte-identical kernel.c/kir_abi.h/.erl/.rir,
        # the oracle over the core vs the golden pins) and its mutants M1 (through the DSL spec), LG-1 and LG-2.
        g2s = check "g2s-check" g2sKxSrc [ (shenFor p) p.patch p.beam27Packages.erlang ] [] ''
          # Speed (2026-12-13): compile once into a scratch root (the trailing ':' keeps racket's
          # installed roots), so every suite and mutant child reuses rosette's compiled modules.
          export PLTCOMPILEDROOTS="$TMPDIR/zo:"
          raco make -j "''${NIX_BUILD_CORES:-4}" compiler/lang/g2s-kx.rkt compiler/lang/l2-diff.rkt compiler/lang/l3-loop.rkt compiler/lang/inv-x1.rkt
          racket compiler/lang/g2s-kx.rkt
        '';
      });
      devShells = each (system: let p = nixpkgs.legacyPackages.${system}; in {
        # G2S-00: nix develop .#shen -> the pinned shen-jit, shen-jit-stlib and thorn-run on PATH,
        # SHEN_KERNEL = the 43.7 kernel tree (lib/thorn holds the pinned THORN20.shen).
        shen = p.mkShell {
          packages = [ (shenFor p) p.coreutils ];
          SHEN_KERNEL = "${shenFor p}/share/shen/kernel";
        };
        # Light shell for focused `raco test compiler/<module>.rkt` runs (G1-01).
        kir = p.mkShell {
          PLTCOLLECTS = "${rosette}:";
          packages = [ p.racket p.z3 ];
        };
        # nix develop: full toolchain plus ephemeral Postgres + MySQL 8.0 on Unix sockets, torn down on exit.
        # SPEC_FUT_NO_DB=1 nix develop skips starting the databases.
        # G2-02: they start from the same pre-initialized data dirs as checks.db-sandbox.
        default = p.mkShell {
          PLTCOLLECTS = "${rosette}:";
          SPEC_FUT_PG_DATADIR = pgDatadir p;
          SPEC_FUT_MYSQL_DATADIR = mysqlDatadir p;
          packages = [ p.racket p.z3 p.maude p.beam27Packages.erlang p.pkg-config ]
            ++ pgDeps p ++ mysqlDeps p ++ sqliteDeps p;
          shellHook = ''
            if [ -z "''${SPEC_FUT_NO_DB:-}" ]; then
              . ${./nix/db-sandbox.sh}
              trap db_sandbox_stop EXIT
              pg_sandbox_start && mysql_sandbox_start \
                && db_sandbox_reap_on_exit $$ \
                && echo "db sandboxes: psql (PGHOST=$PGHOST)  mysql (socket $MYSQL_UNIX_PORT)"
            fi
          '';
        };
        lynx = p.mkShell {
          PLTCOLLECTS = "${rosette}:";
          packages = [ p.beam27Packages.erlang p.beam27Packages.elixir p.racket p.z3 p.git ];
          shellHook = ''
            echo "Lynx Tier 1.5 devShell ready (Erlang, Elixir, Racket, Z3)."
            echo "Ensure Lean >= 4.36.0 is installed via elan, then run: sh checks/check-lynx.sh"
          '';
        };
      });
    };
}
