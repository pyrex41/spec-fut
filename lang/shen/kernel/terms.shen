\\ G2S term kernel (G2S-03; G2S-DESIGN §1.3 "Term kernel", §1.6, §2.4; DSL-KERNEL K7-K9, K11).
\\ tcb-report class: checked. Differentials: the KX corpus (compiler/lang/g2s-kx.rkt, Shen
\\ verdicts equal the hand labels in both directions) and compiler/lang/kernel-sound.rkt. Mutant:
\\ checks/mutants/KX-1.patch (is-null granted on nn); also KX-2.patch, EM-LP1.patch; G2S-03c (DML
\\ writes, pages, respond headers): KX-3.patch, KX-4.patch, KX-5.patch, KX-10.patch, KX-11.patch.
\\ G2S-03b b-eff (the post phase, EM-01; suite eff against effect-sig/protocol-rules): EFX-1, EFX-2.
\\
\\ The S-IR terms typed here are produced from DSL source by forms.shen. Indexed families:
\\   (expr T N)   T a value type, N in {nn, nl}: derived nullability (left-join lifts to nl)
\\   (pred N)     3-valued; (pred nl) is the upper bound, so every pred rule has an nl variant
\\   prop         2-valued claims: true?/false?/unknown?, (pred nn), boolean exprs
\\   (stmt I J), (stmts I J)  I, J in {out, post, (in D), (err D), done}; D is z, (s D), or dz under a
\\                dry-run outer transaction (G2S-DESIGN §1.6): out -tx-> (in (s z)) -> post; a dry-run
\\                body starts at (in (s dz)), where every tx is a savepoint. post is out right after
\\                an outermost commit (protocol-rules' `committed`, G2-29): a post-commit emit needs
\\                it (EM-01), and a list ending at post also ends at out ([] : (stmts post out))
\\   (rel D)      a relation over database D (one database per query, K4)
\\ These mirror the authoritative Racket judgments (protocol-rules, effect-sig, op-elab, q-rules);
\\ Shen typing is early feedback, never evidence (K13 #14). Racket-only items are listed in
\\ lang/shen/kx/labels.rktd (disposition).

\\ ---------------------------------------------------------------- base facts
(datatype g2s-facts
  ____________
  i64 : int-ty;

  ____________
  i64 : eqable;

  _____________
  i64 : ordable;

  ________________
  boolean : eqable;

  _____________
  date : eqable;

  ______________
  date : ordable;

  _________________
  datetime : eqable;

  __________________
  datetime : ordable;

  _______________
  instant : eqable;

  __________________
  (text C) : eqable;

  ___________________
  (text C) : ordable;

  T : (table D);
  __________________
  (rows T) : eqable;

  __________
  out : live;

  ___________
  post : live;

  _____________
  (in D) : live;

  \\ a response may end any path that has not already ended (an on-arm starts at (err D))
  __________
  out : open;

  ___________
  post : open;

  _____________
  (in D) : open;

  ______________
  (err D) : open;)

\\ ---------------------------------------------------------------- expressions
(datatype g2s-expr
  V : T;
  _____________________
  [lit V] : (expr T nn);

  S : string;
  __________________________________
  [lit-text S] : (expr (text C) nn);

  S : string;
  _________________________
  [i64 S] : (expr i64 nn);

  ______________________________
  [none] : (expr (option T) nn);

  E : (expr T nn);
  ________________________________
  [some E] : (expr (option T) nn);

  _________________________
  [unit] : (expr unit nn);

  A : (expr T1 nn); T1 : int-ty; B : (expr T2 nn); T2 : int-ty;
  ____________________________________________________________
  [add A B] : (expr i64 nn);

  A : (expr T1 N); T1 : int-ty; B : (expr T2 M); T2 : int-ty;
  ___________________________________________________________
  [add A B] : (expr i64 nl);

  A : (expr T1 nn); T1 : int-ty; B : (expr T2 nn); T2 : int-ty;
  ____________________________________________________________
  [sub A B] : (expr i64 nn);

  A : (expr T1 N); T1 : int-ty; B : (expr T2 M); T2 : int-ty;
  ___________________________________________________________
  [sub A B] : (expr i64 nl);

  A : (expr T1 nn); T1 : int-ty; B : (expr T2 nn); T2 : int-ty;
  ____________________________________________________________
  [min2 A B] : (expr i64 nn);

  A : (expr T1 nn); T1 : int-ty; B : (expr T2 nn); T2 : int-ty;
  ____________________________________________________________
  [max2 A B] : (expr i64 nn);

  \\ div: Q-IR only (queries and qfn); unavailable in K-IR, banned in defn and ops (DV-1)
  A : (expr T1 N); T1 : int-ty; B : (expr T2 M); T2 : int-ty;
  ___________________________________________________________
  [div A B] : (expr i64 nl);

  \\ comparability: same eqable/ordable type (text: same collation), or two integer types
  A : (expr T nn); B : (expr T nn); T : eqable;
  _____________________________________________
  [cmp A B] : (cmp-eq nn);

  A : (expr T N); B : (expr T M); T : eqable;
  ___________________________________________
  [cmp A B] : (cmp-eq nl);

  A : (expr T1 nn); T1 : int-ty; B : (expr T2 nn); T2 : int-ty;
  ____________________________________________________________
  [cmp A B] : (cmp-eq nn);

  A : (expr T1 N); T1 : int-ty; B : (expr T2 M); T2 : int-ty;
  ___________________________________________________________
  [cmp A B] : (cmp-eq nl);

  A : (expr T nn); B : (expr T nn); T : ordable;
  ______________________________________________
  [cmp A B] : (cmp-ord nn);

  A : (expr T N); B : (expr T M); T : ordable;
  ____________________________________________
  [cmp A B] : (cmp-ord nl);

  A : (expr T1 nn); T1 : int-ty; B : (expr T2 nn); T2 : int-ty;
  ____________________________________________________________
  [cmp A B] : (cmp-ord nn);

  A : (expr T1 N); T1 : int-ty; B : (expr T2 M); T2 : int-ty;
  ___________________________________________________________
  [cmp A B] : (cmp-ord nl);

  \\ kernel comparisons (2-valued, nn operands; eq on an option is a type error)
  [cmp A B] : (cmp-eq nn);
  ___________________________
  [eq A B] : (expr boolean nn);

  [cmp A B] : (cmp-eq nn);
  ___________________________
  [ne A B] : (expr boolean nn);

  [cmp A B] : (cmp-ord nn);
  ___________________________
  [le A B] : (expr boolean nn);

  [cmp A B] : (cmp-ord nn);
  ___________________________
  [lt A B] : (expr boolean nn);

  [cmp A B] : (cmp-ord nn);
  ___________________________
  [ge A B] : (expr boolean nn);

  [cmp A B] : (cmp-ord nn);
  ___________________________
  [gt A B] : (expr boolean nn);

  O : (expr (option T) nn); V : (expr T nn);
  __________________________________________
  [some-is O V] : (expr boolean nn);

  C : (expr boolean nn); A : (expr T N); B : (expr T N);
  ______________________________________________________
  [if C A B] : (expr T N);

  if (k.coll-known? C)
  E : (expr (text C1) N);
  ______________________________
  [collate E C] : (expr (text C) N);

  A : (expr T N); B : (expr T nn);
  _________________________________
  [coalesce A B] : (expr T nn);

  A : (expr (option T) nn); B : (expr T nn);
  __________________________________________
  [get-or A B] : (expr T nn);

  E : (expr (text C) nn);
  _______________________________
  [trim E] : (expr (text C) nn);

  E : (expr (text C) nn);
  __________________________________
  [blank? E] : (expr boolean nn);

  E : (expr instant nn);
  ______________________________
  [today-of E] : (expr date nn);

  E : (expr T nn); T : int-ty;
  ___________________________________
  [to-text E] : (expr (text C) nn);

  E : (expr (text C) nn); N : (expr i64 nn); P : (expr (text C) nn);
  ___________________________________________________________________
  [pad-left-nontrunc E N P] : (expr (text C) nn);

  Es : (texts C);
  _________________________________
  [concat | Es] : (expr (text C) nn);

  E : (expr (text C) nn);
  ____________________
  [E] : (texts C);

  E : (expr (text C) nn); Es : (texts C);
  ________________________________________
  [E | Es] : (texts C);

  ____________________________
  [record] : (expr rnil nn);

  E : (expr T nn); [record | Fs] : (expr Ts nn);
  ______________________________________________________
  [record [F E] | Fs] : (expr (rcons F T Ts) nn);

  \\ op-level boolean connectives (2-valued); or/not are sugar onto if (G2S-DESIGN §1.5)
  Es : bools;
  _________________________________
  [and | Es] : (expr boolean nn);

  Es : bools;
  ________________________________
  [or | Es] : (expr boolean nn);

  E : (expr boolean nn);
  ________________________________
  [not E] : (expr boolean nn);

  E : (expr boolean nn);
  ______________
  [E] : bools;

  E : (expr boolean nn); Es : bools;
  ___________________________________
  [E | Es] : bools;)

\\ ---------------------------------------------------------------- 3-valued predicates
(datatype g2s-pred
  [cmp A B] : (cmp-eq N);
  _______________________
  [= A B] : (pred N);

  [cmp A B] : (cmp-eq N);
  ________________________
  [<> A B] : (pred N);

  [cmp A B] : (cmp-ord N);
  ________________________
  [< A B] : (pred N);

  [cmp A B] : (cmp-ord N);
  _________________________
  [<= A B] : (pred N);

  [cmp A B] : (cmp-ord N);
  ________________________
  [> A B] : (pred N);

  [cmp A B] : (cmp-ord N);
  _________________________
  [>= A B] : (pred N);

  [cmp A B] : (cmp-eq N);
  _______________________________
  [null-safe-eq A B] : (pred nn);

  \\ is-null / not-null need derived nullability nl (A9, C18; KX-1)
  A : (expr T nl);
  ________________________
  [is-null A] : (pred nn);

  A : (expr T nl);
  ________________________
  [is-null A] : (pred nl);

  A : (expr T nl);
  _________________________
  [not-null A] : (pred nn);

  A : (expr T nl);
  _________________________
  [not-null A] : (pred nl);

  A : (expr T N); T : eqable; Es : (exprs T);
  ___________________________________________
  [in A | Es] : (pred nl);

  A : (expr T nn); T : eqable; Es : (exprs-nn T);
  _______________________________________________
  [in A | Es] : (pred nn);

  \\ a boolean expression is a predicate (2-valued when nn)
  E : (expr boolean N);
  _____________________
  E : (pred N);

  E : (expr (text C) nn); P : (expr (text C) nn);
  _______________________________________________
  [contains E P] : (pred nn);

  E : (expr (text C) N); P : (expr (text C) nn);
  ______________________________________________
  [contains E P] : (pred nl);

  Ps : (preds N);
  ___________________
  [and | Ps] : (pred N);

  Ps : (preds N);
  __________________
  [or | Ps] : (pred N);

  P : (pred N);
  ___________________
  [not P] : (pred N);

  P : (pred N);
  ______________
  [P] : (preds N);

  P : (pred M);
  _______________
  [P] : (preds nl);

  P : (pred nn); [Q | Ps] : (preds nn);
  _____________________________________
  [P Q | Ps] : (preds nn);

  P : (pred M); [Q | Ps] : (preds K);
  ___________________________________
  [P Q | Ps] : (preds nl);

  E : (expr T N);
  ________________
  [E] : (exprs T);

  E : (expr T N); Es : (exprs T);
  _______________________________
  [E | Es] : (exprs T);

  E : (expr T nn);
  ___________________
  [E] : (exprs-nn T);

  E : (expr T nn); Es : (exprs-nn T);
  ___________________________________
  [E | Es] : (exprs-nn T);)

\\ ---------------------------------------------------------------- relations (K8)
(datatype g2s-rel
  T : (table D); A : (row T);
  ___________________________
  [from T A] : (rel D);

  R : (rel D); P : (pred N);
  __________________________
  [where R P] : (rel D);

  R1 : (rel D); R2 : (rel D); P : (pred N);
  _________________________________________
  [join R1 R2 P] : (rel D);

  \\ the right side of a left-join binds its alias as (row-nl T): its columns derive nl (KX-2)
  R1 : (rel D); T : (table D); A : (row-nl T); P : (pred N);
  ___________________________________________________________
  [left-join R1 [from T A] P] : (rel D);

  R : (rel D); Fs : sel-fields;
  _____________________________
  [select R | Fs] : (rel D);

  R : (rel D);
  _________________________
  [distinct R] : (rel D);

  R : (rel D); Ks : (exprs-any); As : aggs;
  __________________________________________
  [group R [keys | Ks] [aggs | As]] : (rel D);

  R : (rel D);
  _________________________
  [exists R] : (pred nn);

  R : (rel D);
  _____________________________
  [not-exists R] : (pred nn);

  ________________
  [] : sel-fields;

  E : (expr T N); Fs : sel-fields;
  ________________________________
  [[F E] | Fs] : sel-fields;

  ___________________
  [] : (exprs-any);

  E : (expr T N); Es : (exprs-any);
  _________________________________
  [E | Es] : (exprs-any);

  __________
  [] : aggs;

  E : (expr T N); T : ordable; As : aggs;
  _______________________________________
  [[F [max E]] | As] : aggs;

  E : (expr T N); T : ordable; As : aggs;
  _______________________________________
  [[F [min E]] | As] : aggs;

  E : (expr T N); T : int-ty; As : aggs;
  ______________________________________
  [[F [sum E]] | As] : aggs;

  As : aggs;
  ________________________
  [[F [count]] | As] : aggs;

  E : (expr T N); As : aggs;
  ________________________________
  [[F [count-col E]] | As] : aggs;)

\\ ---------------------------------------------------------------- statements (K9, §1.6)
(datatype g2s-stmt
  \\ binding statements: the bound name is a hypothesis for the rest of the list. A port read
  \\ (let-port) needs P : port-input, generated only for kinds whose result may be eliminated
  \\ (K6: not append/enqueue, EM-03; not consume-decide, which has no input-word rule, EM-09)
  I : live; E : (expr T N); X : (expr T N) >> Ss : (stmts I K);
  ______________________________________________________________
  [[let X E] | Ss] : (stmts I K);

  [pcall P Op A] : (pres T); P : port-input; P : (port-phase out); X : (expr T nn) >> Ss : (stmts out K);
  ______________________________________________________________________________________
  [[let-port X P Op A] | Ss] : (stmts out K);

  [pcall P Op A] : (pres T); P : port-input; P : (port-phase out); X : (expr T nn) >> Ss : (stmts post K);
  _______________________________________________________________________________________
  [[let-port X P Op A] | Ss] : (stmts post K);

  [pcall P Op A] : (pres T); P : port-input; P : (port-phase in); X : (expr T nn) >> Ss : (stmts (in D) K);
  ________________________________________________________________________________________
  [[let-port X P Op A] | Ss] : (stmts (in D) K);

  \\ the dry-run outer transaction (in (s dz)) stands where the op body starts: pre-tx ports are
  \\ readable there (G2S-DESIGN §1.6; the dry-run body is the op body run inside a rolled-back tx)
  [pcall P Op A] : (pres T); P : port-input; P : (port-phase out); X : (expr T nn) >> Ss : (stmts (in (s dz)) K);
  _______________________________________________________________________________________________
  [[let-port X P Op A] | Ss] : (stmts (in (s dz)) K);

  I : live; QC : (qres Q); X : (res Q) >> Ss : (stmts I K);
  __________________________________________________________
  [[read-one X QC] | Ss] : (stmts I K);

  I : live; QC : (qres Q); Or : (stmts I done); X : (res Q) >> Ss : (stmts I K);
  ______________________________________________________________________________
  [[read-one X QC [or | Or]] | Ss] : (stmts I K);

  I : live; L : (expr (text C) nn); QC : (qres Q); X : (expr T nn) >> Ss : (stmts I K);
  ______________________________________________________________________________________
  [[decode-vocab X T L QC | Opts] | Ss] : (stmts I K);

  \\ GET_LOCK: only inside a transaction; binds (option (int 0 1)), never SqlErr (A2)
  L : lock-name; K : (expr T nn); X : (expr (option lock01) nn) >> Ss : (stmts (in D) K2);
  ________________________________________________________________________________________
  [[lock X L K] | Ss] : (stmts (in D) K2);

  \\ DML: only at (in D) (A6, A7); the on-arm starts at (err D) and ends in done
  Vs : (ivals T); X : (ins-res T) >> Ss : (stmts (in D) K);
  __________________________________________________________
  [[insert X T [values | Vs]] | Ss] : (stmts (in D) K);

  Vs : (ivals T); C : (expr sql-err nn) >> Arm : (stmts (err D) done); X : (ins-res T) >> Ss : (stmts (in D) K);
  _______________________________________________________________________________________________________________
  [[insert X T [values | Vs] [on C | Arm]] | Ss] : (stmts (in D) K);

  Vs : (ivals T); C : (expr sql-err nn) >> Arm : (stmts (err D) (in D)); X : (ins-res T) >> Ss : (stmts (in D) K);
  _________________________________________________________________________________________________________________
  [[insert X T [values | Vs] [on C | Arm]] | Ss] : (stmts (in D) K);

  \\ the other DML writes (G2S-03c; DECIDE ruling 2026-12-10, K8, A6, A7): update-present,
  \\ update-dirty, soft-delete, delete, shaped as W : dml-write (g2s-dml below). Only at (in D); the
  \\ on-arm starts at (err D); NAME binds Ok(affected, last-id) as X : dml-res
  W : dml-write; X : dml-res >> Ss : (stmts (in D) K);
  ____________________________________________________
  [[dml X W] | Ss] : (stmts (in D) K);

  W : dml-write; C : (expr sql-err nn) >> Arm : (stmts (err D) done); X : dml-res >> Ss : (stmts (in D) K);
  _________________________________________________________________________________________________________
  [[dml X W [on C | Arm]] | Ss] : (stmts (in D) K);

  W : dml-write; C : (expr sql-err nn) >> Arm : (stmts (err D) (in D)); X : dml-res >> Ss : (stmts (in D) K);
  ___________________________________________________________________________________________________________
  [[dml X W [on C | Arm]] | Ss] : (stmts (in D) K);

  \\ read-page (G2S-03c; K9, L§8.3): only a page query (result (page ...)), whose generated call fact
  \\ is (qpage T) with T the row table; binds X : (page T) (g2s-page below)
  I : live; QC : (qpage T); X : (page T) >> Ss : (stmts I K);
  ___________________________________________________________
  [[read-page X QC] | Ss] : (stmts I K);

  \\ swallow (A6 + erratum E5): the body is scoped; after it only (default v e) names are bound (SW-2)
  if (element? Ca [sql throwable])
  I : live; Ss : (stmts I I); [bind-defaults Ds Rest] : (stmts I K);
  ___________________________________________________________________
  [[swallow [as Tag] [catches Ca] [defaults | Ds] Ss] | Rest] : (stmts I K);

  Rest : (stmts I K);
  ___________________________________
  [bind-defaults [] Rest] : (stmts I K);

  E : (expr T N); V : (expr T N) >> [bind-defaults Ds Rest] : (stmts I K);
  _________________________________________________________________________
  [bind-defaults [[default V E] | Ds] Rest] : (stmts I K);

  \\ collect-errors [PROPOSED: D-OPEN 6, E8; drafts only]: names bound in a check flow on
  Rest : (stmts I K);
  ___________________________________________
  [[collect-errors V []] | Rest] : (stmts I K);

  [splice Ss [[collect-errors V Cs] | Rest]] : (stmts I K);
  _________________________________________________________
  [[collect-errors V [[check F | Ss] | Cs]] | Rest] : (stmts I K);

  [splice Ts [[collect-errors V Cs] | Rest]] : (stmts I K);
  _________________________________________________________
  [[collect-errors V [[then | Ts] | Cs]] | Rest] : (stmts I K);

  Cont : (stmts I K);
  ________________________________
  [splice [] Cont] : (stmts I K);

  [S | [splice Ss Cont]] : (stmts I K);
  _____________________________________
  [splice [S | Ss] Cont] : (stmts I K);

  \\ transactions (A4, C11): the body runs one level deeper (a nested tx is a savepoint); names
  \\ bound in the body stay bound after it, as in the op's flat statement order (K9)
  [in-tx Ss out Rest] : (stmts (in (s z)) K);
  ___________________________________________
  [[tx Es Ss] | Rest] : (stmts out K);

  [in-tx Ss out Rest] : (stmts (in (s z)) K);
  ___________________________________________
  [[tx Es Ss] | Rest] : (stmts post K);

  [in-tx Ss [in D] Rest] : (stmts (in (s D)) K);
  ______________________________________________
  [[tx Es Ss] | Rest] : (stmts (in D) K);

  \\ the outermost commit (G2-29 `outermost`): the rest runs at post
  Rest : (stmts post K);
  ____________________________________________
  [in-tx [] out Rest] : (stmts (in (s z)) K);

  Rest : (stmts (in D) K);
  _______________________________________________
  [in-tx [] [in D] Rest] : (stmts (in (s D)) K);

  Rest : (stmts done done);
  ________________________________________
  [in-tx [] O Rest] : (stmts done done);

  [S | [in-tx Ss O Rest]] : (stmts I K);
  ______________________________________
  [in-tx [S | Ss] O Rest] : (stmts I K);

  \\ sequencing
  ___________________
  [] : (stmts I I);

  \\ post is out with a commit just made: a list ending at post also ends at out (a when, if or
  \\ swallow body whose path commits types at the phase it started in)
  _________________________
  [] : (stmts post out);

  S : (stmt I J); Ss : (stmts J K);
  _________________________________
  [S | Ss] : (stmts I K);


  ______________________________________
  [savepoint N] : (stmt (in D) (in D));

  ____________________________________
  [release N] : (stmt (in D) (in D));

  ________________________________________
  [rollback-to N] : (stmt (in D) (in D));

  ________________________________________
  [rollback-to N] : (stmt (err D) (in D));

  \\ control
  I : live; C : (expr boolean nn); Ss : (stmts I I);
  ___________________________________________________
  [when C Ss] : (stmt I I);

  I : live; C : (expr boolean nn); Ss : (stmts I done);
  _____________________________________________________
  [when C Ss] : (stmt I I);

  I : live; C : (expr boolean nn); Ss : (stmts I I);
  ___________________________________________________
  [unless C Ss] : (stmt I I);

  I : live; C : (expr boolean nn); Ss : (stmts I done);
  _____________________________________________________
  [unless C Ss] : (stmt I I);

  I : live; C : (expr boolean nn); S1 : (stmts I J); S2 : (stmts I J);
  ____________________________________________________________________
  [if C S1 S2] : (stmt I J);

  \\ responses: every path reaches exactly one respond/fail
  I : open; E : http-err;
  ________________________________
  [fail E | Args] : (stmt I done);

  I : open;
  _______________________________
  [abort | Args] : (stmt I done);

  \\ the macro always gives respond a headers slot, (headers) when absent; serialize is codec-only
  \\ (Racket) and is not part of the term. Every header value is typed (G2S-03c: link-header)
  I : open; S : (expr i64 nn); B : (expr T nn); Hs : resp-headers;
  _________________________________________________________________
  [respond S B [headers | Hs]] : (stmt I done);

  \\ effects (A4, C11, EM-01/07): post-commit only right after an outermost commit (G2S-03b b-eff:
  \\ protocol-rules rejects it before any commit and inside every transaction)
  [pcall P Op A] : (pres T); P : port-post-commit;
  _________________________________________________________
  [emit P Op A [phase post-commit]] : (stmt post post);

  \\ under a dry-run outer tx a post-commit emit is legal only where the port suppresses it (EM-10)
  [pcall P Op A] : (pres T); P : port-post-commit; P : port-dry-suppress;
  ____________________________________________________________________________
  [emit P Op A [phase post-commit]] : (stmt (in (s dz)) (in (s dz)));

  \\ the as-is in-transaction emit: iff the port declares (legacy-phase in-tx) (L§6, EM-LP1)
  [pcall P Op A] : (pres T); P : port-legacy-in-tx;
  ___________________________________________________________
  [emit P Op A [phase legacy-in-tx]] : (stmt (in D) (in D));

  \\ an invariant's claim, typed in the scope reached at a respond (forms.shen)
  C : prop;
  ____________________
  [hook C] : (stmt I I);)

\\ ---------------------------------------------------------------- claims (K11)
(datatype g2s-claim
  P : (pred N);
  _______________
  [true? P] : prop;

  P : (pred N);
  ________________
  [false? P] : prop;

  P : (pred N);
  __________________
  [unknown? P] : prop;

  Ps : props;
  _________________
  [and | Ps] : prop;

  Ps : props;
  ________________
  [or | Ps] : prop;

  [P] : props;
  _______________
  [not P] : prop;

  [A B] : props;
  ______________________
  [implies A B] : prop;

  P : prop;
  ____________
  [P] : props;

  P : (pred nn);
  ______________
  [P] : props;

  P : (expr boolean nn);
  ______________________
  [P] : props;

  [P] : props; [Q | Ps] : props;
  ______________________________
  [P Q | Ps] : props;

  if (element? S [pre post])
  T : (table D); R : (row T) >> [P] : props;
  __________________________________________
  [forall-row R T S P] : prop;

  if (element? S [pre post])
  T : (table D); R : (row T) >> [P] : props;
  __________________________________________
  [exists-row R T S P] : prop;

  if (element? S [pre post])
  T : (table D);
  _________________________________
  [rows T S] : (expr (rows T) nn);

  S : (expr i64 nn);
  _____________________
  [responds S] : prop;

  E : http-err;
  ___________________________
  [responds-error E] : prop;

  if (element? K [insert update-present update-dirty soft-delete delete read-one lock emit])
  _______________________
  [reaches K L] : prop;

  P : tenant-param;
  ______________________
  [tenant-param P] : prop;

  T : (table D);
  _________________________
  [unique T G K W] : prop;)

\\ ---------------------------------------------------------------- DML writes (G2S-03c, K8)
\\ The DECIDE ruling of 2026-12-10 fixes the spelling (forms.shen reads it):
\\   (update-present NAME TABLE (where P) (assign (COL E) ...) [(touch (COL E) ...)] [(on (sql-err S) BODY)])
\\   update-dirty: the same shape; (soft-delete NAME TABLE (where P) [(touch ...)] [(on ...)]);
\\   (delete NAME TABLE (where P) [(on ...)]).
\\ R is the pre-row ([dot R c], by the (row T) column rules): a bare column reads it in P, and in an
\\ assign/touch value unless an input or binder has that name (g2s.dml). assign and touch are column writes,
\\ typed exactly as insert values (ivals T): a column the table does not have, or a value of the
\\ wrong type, has no rule. P is a 3VL WHERE predicate (any N: only T selects a row).
\\ Typing only: changed-rows `affected`, the update-dirty no-op and the touch bump are q-interp's
\\ (G2-23/G2-39); soft-delete's state column is the table's (Racket).
(datatype g2s-dml
  if (element? K [update-present update-dirty])
  R : (row T) >> P : (pred N); R : (row T) >> [A | As] : (ivals T); R : (row T) >> Vs : (ivals T);
  ________________________________________________________________________________________________
  [update K T R [where P] [assign A | As] [touch | Vs]] : dml-write;

  R : (row T) >> P : (pred N); R : (row T) >> Vs : (ivals T);
  ____________________________________________________________
  [soft-delete T R [where P] [touch | Vs]] : dml-write;

  T : (table Db); R : (row T) >> P : (pred N);
  _____________________________________________
  [delete T R [where P]] : dml-write;

  \\ Ok(affected, last-id): affected = MySQL changed rows (A7); last-id is LAST_INSERT_ID(), an i64
  \\ (not the table's id type: an UPDATE does not set it)
  X : dml-res;
  _________________________________
  [dot X affected] : (expr i64 nn);

  X : dml-res;
  ________________________________
  [dot X last-id] : (expr i64 nn);)

\\ ---------------------------------------------------------------- pages (G2S-03c, K8, L§8.3, L§11)
\\ Typing only. The order-totality and keyset lemmas (4 NULL cases, A10) are Racket-only
\\ judgments (DSL-KERNEL K8) and land at M1b; here only shape and types are checked.
\\ No asc/desc: the construct table has no direction row (G2S-LANGUAGE NG-3).
(datatype g2s-page
  \\ an order key is any comparable scalar column or expression: enums order by declaration index
  \\ (G2-24 corpus 7b), so mysql-enum keys are allowed (A9 bans only MIN/MAX/range on them)
  E : (expr T N); T : eqable;
  ___________________________
  E : order-key;

  if (element? W [nulls-low nulls-high])
  E : (expr T N); T : eqable;
  ______________________________________
  [W E] : order-key;

  K : order-key;
  ________________
  [K] : order-keys;

  K : order-key; [K2 | Ks] : order-keys;
  ______________________________________
  [K K2 | Ks] : order-keys;

  \\ (order REL KEY ...): an ordered relation is still a relation of its database
  R : (rel D); Ks : order-keys;
  _____________________________
  [order R | Ks] : (rel D);

  \\ (keyset REL (order KEY ...) (cursor C) (limit L) (probe P)): the only body of a page query
  \\ (forms.shen types a query with (result (page ...)) at (keyset-rel Db)), so a page without an
  \\ order clause has no rule. C is the query's (option CURSOR) parameter, CURSOR a declared cursor type
  R : (rel D); Ks : order-keys; C : (expr (option Cur) nn); Cur : cursor-ty; L : (expr T nn); T : int-ty; P : (expr i64 nn);
  ___________________________________________________________________________________________________________________
  [keyset R [order | Ks] [cursor C] [limit L] [probe P]] : (keyset-rel D);

  \\ the page result {rows, has_more, next, prev} (L§8.3); next/prev are opaque cursors or none
  X : (page T);
  ______________________________
  [dot X rows] : (page-rows T);

  X : (page T);
  ____________________________________________
  [dot X next] : (expr (option page-cursor) nn);

  X : (page T);
  ____________________________________________
  [dot X prev] : (expr (option page-cursor) nn);

  X : (page T);
  _____________________________________
  [dot X has_more] : (expr boolean nn);

  \\ (map PAGE.rows (row R E)): row by row; R is a page row of T, whose columns cross the
  \\ option<->nl boundary at the binding (generated (prow T) rules: a nullable column is an option)
  Rs : (page-rows T); R : (prow T) >> E : (expr A nn);
  ____________________________________________________
  [map Rs [row R E]] : (expr (array A) nn);

  N : (expr (option page-cursor) nn); P : (expr (option page-cursor) nn);
  ______________________________________________________________________
  [link-header N P] : (expr link-value nn);

  \\ respond headers: (headers (NAME E) ...), every value an nn expression
  _________________
  [] : resp-headers;

  E : (expr T nn); Hs : resp-headers;
  ___________________________________
  [[H E] | Hs] : resp-headers;)
