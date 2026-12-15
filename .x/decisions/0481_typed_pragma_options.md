# Pragma options are one typed value, checked as Agda checks them

agx read `OPTIONS` pragmas word by word into three state fields and ignored
`--sized-types`, `--guardedness`, `--exact-split`, and `-Wno…` settings. It
never compared a module's options with the options of the modules it
imported. Pinned Agda 2.8.0 rejected several modules that agx accepted:

- `{-# OPTIONS --safe --sized-types #-}` with an empty body
  (`[SafeFlagPragma]`).
- `{-# OPTIONS --safe --cubical-compatible --with-K #-}` (`[SafeFlagPragma]`).
- A `COMPILE` pragma under `--safe` (`[PragmaCompiled]`).
- A `--safe` module importing a module without `--safe` that postulates an
  inhabitant of every type (`[CoInfectiveImport]`). This let a postulated
  contradiction reach `--safe` code. The
  [direct-check record](0461_safe_imports_coinfective.md) proves that checking
  direct imports suffices.
- A `--without-K` module importing a module that proves UIP with K, and a
  `--cubical-compatible` module importing a `--without-K` module
  (`[CoInfectiveImport]`).

## Rule

[`Options`](../../agda-oxide/semantics/elab/options/options.mli) parses the words of
each `OPTIONS` pragma into one immutable value with Agda 2.8.0's semantics,
taken from `Agda/Interaction/Options/Base.hs`:

- Every boolean pragma flag is unset until an option assigns it, so implied
  defaults behave as in Agda. `--cubical-compatible` implies `--without-K`
  unless K was set explicitly, `--safe` implies `--no-sized-types` unless
  sized types were set, and `--with-K` re-enables erased matches. Derived
  settings use Agda's accessors: `--erasure` also holds when erased matches
  were explicitly turned on, and `--cohesion` holds under `--flat-split`.
- An unrecognized, removed, ambiguous, or malformed option is rejected with
  Agda's `[OptionError]` message. Options are not abbreviated. A word that
  does not start with `-` is a bad option. `--count-clusters` is an error in
  the pinned build.
- After each pragma, a `--safe` module is rejected if its options include any
  setting from Agda's `unsafePragmaOptions`. A later pragma cannot take an
  unsafe setting back. Agda rejects `--safe --rewriting` and the other
  unsafe combinations whether or not agx implements the option, so agx
  rejects them too.
- Only the `OPTIONS` pragmas at the start of the file count: the leading
  pragmas before the module header, or before the first declaration of a
  file without a header. Agda ignores later ones with a benign
  `UselessPragma` warning, and so does agx.
- After all pragmas, a setting that agx does not implement is refused as
  `unsupported: option …`. agx honours `--safe`, `--without-K`, `--with-K`,
  `--cubical-compatible`, and `--postfix-projections`. It also accepts
  settings that do not change what it accepts. `--sized-types` and
  `--guardedness` only enable constructs that agx refuses separately.
  `--exact-split` adds only benign warnings. The display and
  interaction flags are those that Agda ignores when deciding whether to
  recheck an interface (`recheckBecausePragmaOptionsChanged`). Any flag left
  at Agda's default is accepted, whichever option set it. Every other flag,
  `--cubical`, and every option with a numeric or profiling argument is
  refused. Erasure stays refused, as in
  [decision 0147](0147_preserve_erasure_annotations.md). In Agda, `--with-K`
  after `--without-K` or `--cubical-compatible` turns erased matches back on,
  which enables erasure. agx names that cause in its refusal.
- `-W`/`--warning` flags other than `error` and `noerror` only select benign
  warnings and are accepted. agx does not decide every benign warning class
  (for example `CoverageNoExactSplit` or `UnreachableClauses`), so a module
  whose final options make warnings errors is refused as
  `--warning=error`.
- Under `--safe`, outside the embedded builtin modules, the pragmas that
  Agda's `unsafePragma` lists are rejected with Agda's message. These are
  `COMPILE`, `ETA`, `INJECTIVE`, `NON_COVERING`, `NO_POSITIVITY_CHECK`,
  `NO_UNIVERSE_CHECK`, `NON_TERMINATING`, `POLARITY`, and `TERMINATING`.
  Without `--safe` they keep their earlier treatment.

Each checked module's interface records its options. When a module imports
another, agx applies Agda's `infectiveCoinfectiveOptions` to the importer's
options and the imported module's recorded options. This includes the
`--cubical-compatible` exception for modules that keep K without `--safe`.
The interface travels in the session's module table, so the shared import
snapshots, the serial cache, and the language server reuse the options that
the module was actually checked with. A module checked first for a
permissive importer cannot satisfy a stricter importer later. `Agda.Primitive`
is exempt, as it is in Agda.

## Evidence

- Agda 2.8.0 probes fixed the ambiguous points. `--safe --sized-types`
  followed by `--no-sized-types` is rejected. `--safe --no-termination-check
  --termination-check` in one pragma is accepted. `--without` and `--no-safe`
  are unrecognized. An `OPTIONS --safe` after the header leaves a postulate
  accepted. `-WnoTerminationIssue` is a benign warning. A plain module
  importing a `--cubical-compatible --with-K` module is rejected with
  `InfectiveImport` for both `--erasure` and `--erased-matches`.
- [`options_test.ml`](../../agda-oxide/semantics/elab/options/options_test.ml) covers
  parsing errors, unsafe sets, refusals, and the import rules.
  [`pragmas_test.ml`](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
  covers the checker: rejection under `--safe`, misplaced pragmas, and an
  imported module that keeps its own options after a permissive importer
  loaded it first.
- Owned fixtures in `.x/fixtures/owned/rejected/options/` cover each
  rejection above. Their imported helpers are in `imported/`. `./x oracle`
  confirms the upstream error named in each header. It also confirms the 973
  owned feature cases. The eight feature cases listed as wrong acceptances
  for this lane are now rejected and are removed from
  `feature_known_wrong_acceptances.txt`: ch32 ex11, ch33 ex13, ex17, ex25,
  and ex27, ch43 ex16, ch46 ex09, and ch50 ex16. Twenty-five other cases changed
  from refused to rejected with Agda's error. These are the ch33 option and
  pragma cases, the `--safe` pragma cases in ch25 to ch27, ch41 ex13, and
  ch45 ex28. ch07 ex22 (`--no-exact-split`) is now accepted. ch32 ex08
  (`--without-K --with-K`) is now refused, because those options enable
  erasure.
- A corpus run of all 2,919 fixture modules accepted 935. No module failed
  with an option error, a `--safe` error, or an import compatibility error.
  The remaining option refusals predate this change: `--lossy-unification`,
  `--cubical`, `--erased-cubical`, `--rewriting`, `--level-universe`, and
  `--allow-unsolved-metas`. The cubical library sets `--cubical` in its
  `.agda-lib`, which agx does not read. One cubical conformance case now
  stops at a missing cubical builtin instead of at `--no-exact-split`.
- [`options.agda`](../../agda-oxide/semantics/elab/options/options.agda) proves that
  infective and coinfective compatibility compose along import chains. Under
  `--safe` the `--cubical-compatible` exception is plain coinfectiveness.
  Once a pragma is refused, later pragmas do not change the outcome. These
  are specification proofs about the model, not about the OCaml code.

## Open questions

- agx has no command-line or `.agda-lib` options. Agda applies a library's
  `flags:` before a file's pragmas. A library that sets options that way is
  checked by agx without them.
- `--warning=error` stays refused until agx reports every benign warning
  class that Agda would report for the accepted language.
- The real `Agda.Builtin` modules also declare `--level-universe` and, for
  some, `--no-universe-polymorphism`. agx's embedded copies omit both.
  Both are coinfective and agx refuses them in user modules, so no importer
  can observe the difference.
