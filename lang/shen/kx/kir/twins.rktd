;; KX-full stage b-kir (G2S-03b): twins comparing the Shen leg against kir-sig (G2-13).
;; tcb-report class: out (test corpus). Run by compiler/lang/g2s-kx.rkt --suite kir.
;;
;; The verdict oracle is kir-sig's parse-signature, run in-process (no hand verdict label): a
;; case's Shen verdict (its DSL text typed by the pinned Shen through g2s-decl and the kernel,
;; G2S-R1 mapping) must equal kir-sig's verdict on its JSON twin, PASS = accepted and REJECT =
;; a kir-sig diagnostic, in both directions. ERROR or UNKNOWN on either side is red.
;; The role (pass | fail) is corpus integrity, not the verdict: a fail twin must be rejected by
;; kir-sig at its site (the diagnostic's rule, and its reason matching the site's format string)
;; and by Shen in its named definition; a pass twin must be accepted by kir-sig. A vacuous twin
;; (e.g. a malformed JSON skeleton that "agrees" with every fail case) is therefore red.
;;
;; (cases (NAME pass SITE SHEN TYPES USE) | (NAME fail SITE SHEN-DEF SHEN TYPES USE) ...)
;;   SHEN   the whole .g2s.shen module text (no prelude; names legal on both sides, see below)
;;   TYPES  the kir-sig `types` table as a jsexpr (#hasheq literal)
;;   USE    how the JSON twin uses the type in a minimal signature (g2s-kx.rkt kir-spec):
;;          (out T)     an output field r of type T, (out T V) and reject_values r = V
;;          (sel T (S ...)) a selector of type T with transition rows S ... in order
;;   Shen uses mirror them: a literal V produced at T is (defn r {i64 --> T} N -> V); an enum
;;   value is (enum T tag) in a formatter; an eliminating use is (defn r {T --> B} N -> N).
;; (neighbours (FAIL PASS) ...): every fail twin once, with the pass twin differing only in the
;;   construct under test.
;; (known (NAME SHEN-VERDICT SITE SHEN TYPES USE WHY) ...): recorded divergences, outside the
;;   twins and asserted exactly (Shen verdict as recorded, kir-sig rejecting at SITE), so a change
;;   either way is seen. Each is reported for a ruling (wf3/G2S-03b-kir/RECORD.md).
;; (dispositions (ID RULE FORMAT twin) | (ID RULE FORMAT no-schema WHY) ...): every rejection
;;   site of compiler/kir-sig.rkt, a (fail RULE FORMAT ...) or (unique! RULE WHAT ...) call
;;   (FORMAT "unique! WHAT"); the suite extracts the sites from kir-sig.rkt and requires this list
;;   to equal them exactly, every twin site to have a fail twin and every fail twin a twin site.
;;
;; Names: kir-sig takes [a-z][a-z0-9_]* identifiers and [A-Za-z][A-Za-z0-9_]* type names; the
;; DSL's kebab-case (seq-num, mysql-enum, json-bool) is mapped by dsl-read (G2S-04b). Until then
;; the JSON twins are hand-written: the DSL names here are single words, the storage spelling
;; mysql-enum is written mysql_enum on the JSON side, and the DSL (int W signed|unsigned) is
;; {"int": {"bits": W, "signed": true|false}}. A wrong hand translation is a common mode of this
;; corpus until G2S-04b replaces it with dsl-read's elaboration.
((cases
  ;; T-RANGE literal introduction (g2s-gen range-guard, k.lit-in?) vs kir-sig int-range erasure
  ;; and the reject_values bound check: the boundaries of every admitted width, signed and
  ;; unsigned, with and without (min)/(max)
  (lit-i8-hi-pass pass reject-values "(type small (int 8 signed))\n(defn r {i64 --> small} N -> 127)"
   #hasheq((small . #hasheq((int . #hasheq((bits . 8) (signed . #t)))))) (out "small" 127))
  (lit-i8-hi-fail fail reject-values r "(type small (int 8 signed))\n(defn r {i64 --> small} N -> 128)"
   #hasheq((small . #hasheq((int . #hasheq((bits . 8) (signed . #t)))))) (out "small" 128))
  (lit-i8-lo-pass pass reject-values "(type small (int 8 signed))\n(defn r {i64 --> small} N -> -128)"
   #hasheq((small . #hasheq((int . #hasheq((bits . 8) (signed . #t)))))) (out "small" -128))
  (lit-i8-lo-fail fail reject-values r "(type small (int 8 signed))\n(defn r {i64 --> small} N -> -129)"
   #hasheq((small . #hasheq((int . #hasheq((bits . 8) (signed . #t)))))) (out "small" -129))
  (lit-ref-hi-pass pass reject-values "(type pct (int 8 signed (min 0) (max 100)))\n(defn r {i64 --> pct} N -> 100)"
   #hasheq((pct . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . 0) (max . 100)))) (out "pct" 100))
  (lit-ref-hi-fail fail reject-values r "(type pct (int 8 signed (min 0) (max 100)))\n(defn r {i64 --> pct} N -> 101)"
   #hasheq((pct . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . 0) (max . 100)))) (out "pct" 101))
  (lit-ref-lo-pass pass reject-values "(type pct (int 8 signed (min 0) (max 100)))\n(defn r {i64 --> pct} N -> 0)"
   #hasheq((pct . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . 0) (max . 100)))) (out "pct" 0))
  (lit-ref-lo-fail fail reject-values r "(type pct (int 8 signed (min 0) (max 100)))\n(defn r {i64 --> pct} N -> -1)"
   #hasheq((pct . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . 0) (max . 100)))) (out "pct" -1))
  (lit-u16-hi-pass pass reject-values "(type u16 (int 16 unsigned))\n(defn r {i64 --> u16} N -> 65535)"
   #hasheq((u16 . #hasheq((int . #hasheq((bits . 16) (signed . #f)))))) (out "u16" 65535))
  (lit-u16-hi-fail fail reject-values r "(type u16 (int 16 unsigned))\n(defn r {i64 --> u16} N -> 65536)"
   #hasheq((u16 . #hasheq((int . #hasheq((bits . 16) (signed . #f)))))) (out "u16" 65536))
  (lit-u16-lo-pass pass reject-values "(type u16 (int 16 unsigned))\n(defn r {i64 --> u16} N -> 0)"
   #hasheq((u16 . #hasheq((int . #hasheq((bits . 16) (signed . #f)))))) (out "u16" 0))
  (lit-u16-lo-fail fail reject-values r "(type u16 (int 16 unsigned))\n(defn r {i64 --> u16} N -> -1)"
   #hasheq((u16 . #hasheq((int . #hasheq((bits . 16) (signed . #f)))))) (out "u16" -1))
  (lit-u24-hi-pass pass reject-values "(type u24 (int 24 unsigned (min 1)))\n(defn r {i64 --> u24} N -> 16777215)"
   #hasheq((u24 . #hasheq((int . #hasheq((bits . 24) (signed . #f))) (min . 1)))) (out "u24" 16777215))
  (lit-u24-hi-fail fail reject-values r "(type u24 (int 24 unsigned (min 1)))\n(defn r {i64 --> u24} N -> 16777216)"
   #hasheq((u24 . #hasheq((int . #hasheq((bits . 24) (signed . #f))) (min . 1)))) (out "u24" 16777216))
  (lit-u24-lo-pass pass reject-values "(type u24 (int 24 unsigned (min 1)))\n(defn r {i64 --> u24} N -> 1)"
   #hasheq((u24 . #hasheq((int . #hasheq((bits . 24) (signed . #f))) (min . 1)))) (out "u24" 1))
  (lit-u24-lo-fail fail reject-values r "(type u24 (int 24 unsigned (min 1)))\n(defn r {i64 --> u24} N -> 0)"
   #hasheq((u24 . #hasheq((int . #hasheq((bits . 24) (signed . #f))) (min . 1)))) (out "u24" 0))
  (lit-i32-hi-pass pass reject-values "(type i32 (int 32 signed))\n(defn r {i64 --> i32} N -> 2147483647)"
   #hasheq((i32 . #hasheq((int . #hasheq((bits . 32) (signed . #t)))))) (out "i32" 2147483647))
  (lit-i32-hi-fail fail reject-values r "(type i32 (int 32 signed))\n(defn r {i64 --> i32} N -> 2147483648)"
   #hasheq((i32 . #hasheq((int . #hasheq((bits . 32) (signed . #t)))))) (out "i32" 2147483648))
  (lit-i32-lo-pass pass reject-values "(type i32 (int 32 signed))\n(defn r {i64 --> i32} N -> -2147483648)"
   #hasheq((i32 . #hasheq((int . #hasheq((bits . 32) (signed . #t)))))) (out "i32" -2147483648))
  (lit-i32-lo-fail fail reject-values r "(type i32 (int 32 signed))\n(defn r {i64 --> i32} N -> -2147483649)"
   #hasheq((i32 . #hasheq((int . #hasheq((bits . 32) (signed . #t)))))) (out "i32" -2147483649))
  (lit-i64-hi-pass pass reject-values "(type k64 (int 64 signed (min -1000) (max 1000)))\n(defn r {i64 --> k64} N -> 1000)"
   #hasheq((k64 . #hasheq((int . #hasheq((bits . 64) (signed . #t))) (min . -1000) (max . 1000)))) (out "k64" 1000))
  (lit-i64-hi-fail fail reject-values r "(type k64 (int 64 signed (min -1000) (max 1000)))\n(defn r {i64 --> k64} N -> 1001)"
   #hasheq((k64 . #hasheq((int . #hasheq((bits . 64) (signed . #t))) (min . -1000) (max . 1000)))) (out "k64" 1001))
  ;; an undeclared type name: Shen has no facts for it, kir-sig cannot resolve it
  (unk-pass pass reject-values "(type small (int 8 signed))\n(defn r {i64 --> small} N -> 1)"
   #hasheq((small . #hasheq((int . #hasheq((bits . 8) (signed . #t)))))) (out "small" 1))
  (unk-fail fail unknown-type r "(defn r {i64 --> small} N -> 1)"
   #hasheq() (out "small" 1))
  ;; an unknown type constructor
  (ctor-pass pass reject-values "(type x (int 8 signed))\n(defn r {i64 --> x} N -> 1)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #t)))))) (out "x" 1))
  (ctor-fail fail no-ctor r "(type x (integer 8 signed))\n(defn r {i64 --> x} N -> 1)"
   #hasheq((x . #hasheq((integer . #hasheq((bits . 8) (signed . #t)))))) (out "x" 1))
  ;; int width and signedness
  (bits-pass pass reject-values "(type x (int 16 signed))\n(defn r {i64 --> x} N -> 1)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 16) (signed . #t)))))) (out "x" 1))
  (bits-fail fail int-bits r "(type x (int 12 signed))\n(defn r {i64 --> x} N -> 1)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 12) (signed . #t)))))) (out "x" 1))
  (sign-fail fail int-bits r "(type x (int 8 sgned))\n(defn r {i64 --> x} N -> 1)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . "sgned")))))) (out "x" 1))
  ;; (min)/(max): min > max, and bounds leaving the width range
  (minmax-pass pass reject-values "(type x (int 8 signed (min 4) (max 5)))\n(defn r {i64 --> x} N -> 4)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . 4) (max . 5)))) (out "x" 4))
  (minmax-fail fail min-gt-max r "(type x (int 8 signed (min 5) (max 4)))\n(defn r {i64 --> x} N -> 4)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . 5) (max . 4)))) (out "x" 4))
  (width-lo-pass pass reject-values "(type x (int 8 signed (min -100)))\n(defn r {i64 --> x} N -> -100)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . -100)))) (out "x" -100))
  (width-lo-fail fail int-width r "(type x (int 8 signed (min -200)))\n(defn r {i64 --> x} N -> -100)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #t))) (min . -200)))) (out "x" -100))
  (width-hi-pass pass reject-values "(type x (int 8 unsigned (max 255)))\n(defn r {i64 --> x} N -> 5)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #f))) (max . 255)))) (out "x" 5))
  (width-hi-fail fail int-width r "(type x (int 8 unsigned (max 256)))\n(defn r {i64 --> x} N -> 5)"
   #hasheq((x . #hasheq((int . #hasheq((bits . 8) (signed . #f))) (max . 256)))) (out "x" 5))
  ;; newtype: only of an int type (eliminating use: the newtype's value read at its base)
  (nt-pass pass newtype-int "(type small (int 8 signed))\n(type x (newtype small))\n(defn r {x --> small} N -> N)"
   #hasheq((small . #hasheq((int . #hasheq((bits . 8) (signed . #t))))) (x . #hasheq((newtype . "x") (of . "small")))) (out "x"))
  (nt-fail fail newtype-int r "(type tx (text (len 9 char) utf8mb4 utf8mb4_bin))\n(type x (newtype tx))\n(defn r {x --> tx} N -> N)"
   #hasheq((tx . #hasheq((text . #hasheq((len . 9))))) (x . #hasheq((newtype . "x") (of . "tx")))) (out "x"))
  ;; enum: storage and entry shape, store spellings, uniqueness (the value is (enum T tag))
  (enum-pass pass enum-shape "(type st (enum (storage int) (on 1) (off 0)))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" 1) ("off" 0))) (storage . "int")))) (out "st"))
  (enst-fail fail enum-shape g2s.fmt.r "(type st (enum (storage float) (on 1) (off 0)))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" 1) ("off" 0))) (storage . "float")))) (out "st"))
  (enwire-pass pass enum-shape "(type st (enum (storage string) (on \"1\" (wire \"ON\")) (off \"0\" (wire \"OFF\"))))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" "1" "ON") ("off" "0" "OFF"))) (storage . "string")))) (out "st"))
  (enwire-fail fail enum-shape g2s.fmt.r "(type st (enum (storage string) (on \"1\" (wire \"ON\")) (off \"0\")))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" "1" "ON") ("off" "0"))) (storage . "string")))) (out "st"))
  (enstore-fail fail enum-spelling g2s.fmt.r "(type st (enum (storage int) (on \"1\") (off 0)))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" "1") ("off" 0))) (storage . "int")))) (out "st"))
  (enmy-pass pass enum-shape "(type k (enum (storage mysql-enum) (bug) (task)))\n(formatter r ((y i64)) k (enum k bug))"
   #hasheq((k . #hasheq((enum . (("bug" "bug") ("task" "task"))) (storage . "mysql_enum")))) (out "k"))
  (enmy-fail fail enum-spelling g2s.fmt.r "(type k (enum (storage mysql-enum) (bug \"bug \") (task)))\n(formatter r ((y i64)) k (enum k bug))"
   #hasheq((k . #hasheq((enum . (("bug" "bug ") ("task" "task"))) (storage . "mysql_enum")))) (out "k"))
  (endup-tag-fail fail enum-unique g2s.fmt.r "(type st (enum (storage int) (on 1) (on 0)))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" 1) ("on" 0))) (storage . "int")))) (out "st"))
  (endup-code-fail fail enum-unique g2s.fmt.r "(type st (enum (storage int) (on 1) (off 1)))\n(formatter r ((y i64)) st (enum st on))"
   #hasheq((st . #hasheq((enum . (("on" 1) ("off" 1))) (storage . "int")))) (out "st"))
  ;; enum-open (a selector type in kir-sig): non-empty, unique
  (eo-pass pass enum-shape "(type o (enum-open a b))\n(formatter r ((y i64)) o (enum o a))"
   #hasheq((o . #hasheq((enum_open . ("a" "b"))))) (sel "o" ("a" "b")))
  (eo-empty-fail fail enum-open-empty g2s.fmt.r "(type o (enum-open))\n(formatter r ((y i64)) o (enum o a))"
   #hasheq((o . #hasheq((enum_open . ())))) (sel "o" ()))
  (eo-dup-fail fail enum-open-unique g2s.fmt.r "(type o (enum-open a a))\n(formatter r ((y i64)) o (enum o a))"
   #hasheq((o . #hasheq((enum_open . ("a" "a"))))) (sel "o" ("a" "a")))
 )
 (neighbours
  (lit-i8-hi-fail lit-i8-hi-pass) (lit-i8-lo-fail lit-i8-lo-pass) (lit-ref-hi-fail lit-ref-hi-pass)
  (lit-ref-lo-fail lit-ref-lo-pass) (lit-u16-hi-fail lit-u16-hi-pass) (lit-u16-lo-fail lit-u16-lo-pass)
  (lit-u24-hi-fail lit-u24-hi-pass) (lit-u24-lo-fail lit-u24-lo-pass) (lit-i32-hi-fail lit-i32-hi-pass)
  (lit-i32-lo-fail lit-i32-lo-pass) (lit-i64-hi-fail lit-i64-hi-pass)
  (unk-fail unk-pass) (ctor-fail ctor-pass) (bits-fail bits-pass) (sign-fail ctor-pass)
  (minmax-fail minmax-pass) (width-lo-fail width-lo-pass) (width-hi-fail width-hi-pass)
  (nt-fail nt-pass) (enst-fail enum-pass) (enwire-fail enwire-pass) (enstore-fail enum-pass)
  (enmy-fail enmy-pass) (endup-tag-fail enum-pass) (endup-code-fail enum-pass)
  (eo-empty-fail eo-pass) (eo-dup-fail eo-pass)
 )
 (known
  (unk-opaque pass unknown-type "(defn r {small --> small} N -> N)" #hasheq() (out "small")
   "Shen gives an undeclared type name no facts, so only a use that needs one (a literal, an elimination) is rejected; an opaque pass-through types. kir-sig rejects the name itself. For a ruling: a lint or g2s-decl check that every signature type name is declared")
  (bool-strict01 pass bool-spelling "(type b (bool strict01))\n(defn r {b --> boolean} B -> B)"
   #hasheq((b . #hasheq((bool . #hasheq((storage . "strict01")))))) (out "b")
   "The Shen leg types any (bool S) as boolean; kir-sig admits only the G2-LANGUAGE §1 storages tinyint01|tinyint_nonzero|yesno_enum. specs/c7-shaped.g2s.shen (G2S-11) declares (bool strict01), not in that registry. For a ruling: the DSL bool spelling registry (and c7-shaped's bool01)")
 )
 (dispositions
  (shape-object "shape" "~a must be a JSON object" no-schema "JSON object shape of the K-IR spec; a .g2s.shen module has no JSON (dsl-read's output shape, G2S-04b)")
  (shape-missing-key "shape" "~a is missing key ~a" no-schema "closed JSON key sets: dsl-read's output shape (G2S-04b)")
  (shape-unknown-key "shape" "~a has unknown key ~a" no-schema "closed JSON key sets: dsl-read's output shape (G2S-04b); the DSL's closed clause sets are the lint's (G2S-02)")
  (name-ident "name" "~a must match ~a without __, got ~s" no-schema "identifier spelling: the DSL kebab->snake map is dsl-read's (G2S-04b); __ is lint name-dunder (G2S-02); Shen symbols carry no spelling rule")
  (name-keyword "name" "~a may not be the keyword ~s" no-schema "C/Erlang/K-IR keywords are an emitter constraint on K-IR names (dsl-read's map, G2S-04b), not a typing judgment")
  (range-int64 "range" "~a must be an int64, got ~s" no-schema "a bound beyond +-(2^61-1) has no Shen guard: its Shen leg is UNKNOWN by design (G2S-R1, G2S-DESIGN §1.3), so it cannot twin a kir-sig verdict")
  (min-gt-max "range" "~a has min ~a > max ~a" twin)
  (unknown-type "type" "~a names unknown type ~s" twin)
  (type-cyclic "type" "~a: type ~s is cyclic" no-schema "a cycle needs type aliases; the DSL has no alias form (DSL-KERNEL K2: every declaration is a constructor), and a newtype cycle has no int base (twinned through newtype-int)")
  (no-ctor "type" "~a has no known type constructor: ~s" twin)
  (newtype-int "type" "~a: newtype must be of an int type" twin)
  (bool-spelling "type" "~a: bad bool storage or wire spelling ~s" no-schema "the Shen leg types every (bool S) as boolean and has no storage/wire registry; the DSL spelling (strict01 in c7-shaped) differs from G2-LANGUAGE §1. Known divergence bool-strict01, reported for a ruling")
  (enum-open-empty "enum" "~a.enum_open is empty" twin)
  (enum-open-unique "enum" "unique! enum_open symbol" twin)
  (enum-shape "enum" "~a: enum needs storage mysql_enum|string|int and uniform [sym, store, wire?] entries" twin)
  (enum-spelling "enum" "~a: enum ~a has a bad store or wire spelling ~s" twin)
  (enum-unique "enum" "unique! ~a enum spelling" twin)
  (type-and-minmax "shape" "~a has type and min/max" no-schema "a JSON field carrying both type and min/max: no DSL spelling (a DSL field has one type)")
  (position-type "type" "~a may not have type ~s" no-schema "signature positions (state, selector, input, output) are machine fields; Shen types no machine at M1a (G2S-LANGUAGE §5)")
  (erasure-word "erasure" "~a: type ~s (~a) has no single-word erasure until G2-15" no-schema "single-word erasure of signature positions: K-IR layout (G2-15), machine fields are not typed by Shen at M1a")
  (int-bits "type" "~a.int needs bits in 8,16,24,32,64 and a boolean signed" twin)
  (int-width "range" "~a min/max leave the int range ~a..~a" twin)
  (len "len" "~a.len must be an integer in 1..1024, got ~s" no-schema "per-field len: machine state layout (K10 machine), not typed by Shen at M1a")
  (shape-spec "shape" "spec must be a JSON object" no-schema "JSON shape: dsl-read's output (G2S-04b)")
  (missing "missing" "spec has no signature; the signature block is required" no-schema "K-IR spec shape: a machine's signature (K10), not typed by Shen at M1a")
  (shape-state "shape" "signature.state must be a non-empty array" no-schema "machine state layout (K10), not typed by Shen at M1a")
  (range-selector "range" "signature.selector takes no min/max" no-schema "machine selector (K10), not typed by Shen at M1a")
  (shape-input "shape" "signature.input must be an array" no-schema "JSON shape: dsl-read's output (G2S-04b)")
  (range-tag-reject "range" "signature.output.tag.reject must be negative (tags are row indices), got ~a" no-schema "machine output tag (K10), not typed by Shen at M1a")
  (shape-reject-values "shape" "signature.output.reject_values names no output field ~a" no-schema "a JSON cross-reference: dsl-read's output (G2S-04b)")
  (reject-values "range" "signature.output.reject_values.~a is outside its field's bounds: ~s" twin)
  (name-port "name" "unique! port" no-schema "port names: effect-sig (G2-29, stage b-eff)")
  (name-assumes "name" "signature.assumes entries must be legacy predicate ids, got ~s" no-schema "legacy predicate ids: the legacy forms (G2-28), skipped by the M1a Shen leg (G2S-LANGUAGE §5)")
  (name-assumption "name" "unique! assumption" no-schema "legacy predicate ids: G2-28, skipped by the M1a Shen leg")
  (name-unique "name" "unique! name" no-schema "frame-name uniqueness across machine fields (K10), not typed by Shen at M1a")
  (diag-unique "diag" "unique! diagnostic key" no-schema "diagnostic model keys: machine layout (K10), not typed by Shen at M1a")
  (shape-array "shape" "~a must be an array" no-schema "JSON shape: dsl-read's output (G2S-04b)")
  (row-array "row" "transitions must be an array" no-schema "machine transitions (K10), not typed by Shen at M1a")
  (row-arity "row" "transition ~a must have ~a columns [name, guard, ~a, contract, effects]" no-schema "machine transitions (K10), not typed by Shen at M1a")
  (row-name "row" "transition ~a name must be a string" no-schema "machine transitions (K10), not typed by Shen at M1a")
  (selector-rows "enum" "signature.selector enum ~s must list the transitions in row order ~s" no-schema "machine selector vs transition rows (K10), not typed by Shen at M1a")
  (erasure-slots "erasure" "effects.ports declare request slots (max_per_step) iff effects.slots holds their words" no-schema "request slots are the elaborator's erasure of port ops (kir-rules, G2-16); effect ports are effect-sig's (G2-29), not typed by Shen at M1a")
  (shape-slot-port "shape" "slot ~a names no port" no-schema "effects.slots is elaborator output (kir-rules, G2-16), no DSL spelling")
 ))
