# Agda's warnings, and --warning=error per warning

agx ignored Agda's benign warnings and refused every module that set
`--warning=error` (`-Werror`, `-W error`), as
[decision 0481](0481_typed_pragma_options.md) recorded. Agda 2.8.0 makes an enabled
warning fatal under that option, so agx could not accept such a module
without risking a module that Agda rejects. Owned feature cases in ch07, ch13,
ch15, ch20, ch21, ch25, ch27, ch38, and ch41 rely on the option.

## Rule

[`Warnings`](../../agda-oxide/semantics/elab/options/warnings.mli) mirrors
`Agda.Interaction.Options.Warnings`: the 157 warning names, spelled as Agda's
flags, the error warnings, the usual and exact-split sets, and the `-W`
updates (`error`, `noerror`, `all`, `warn`, `ignore`, `X`, `noX`). An unknown
flag, or turning off an error warning, is Agda's `WarningProblem` warning.
[`Options`](../../agda-oxide/semantics/elab/options/options.mli) carries the mode.
`--exact-split` changes the exact-split warnings where it is written, and
`--termination-check`, `--positivity-check`, `--allow-unsolved-metas`, and
`--allow-incomplete-matches` govern their warnings as Agda's
`checkPragmaOptions` does.

The checker raises a warning through `Session.warn`, which mirrors Agda's
`warning`. Under `--warning=error` a warning that the current mode enables
stops the check with `[Name] message`. Otherwise it is kept in the module's
state, not in any global, and travels in the module's interface. As in
Agda's `applyFlagsToTCWarnings`, only the warnings that the module's final
options enable are shown. Option warnings are raised under the mode before
their pragma, as Agda raises them. `agx check` prints a checked module's
warnings to standard error with warning severity and keeps exit status 0.
The language server publishes them with severity 2.

agx reports these warnings where Agda does:

- Option warnings: `OptionRenamed` and `WarningProblem`.
- The nicifier's syntactic warnings, found by
  [`Declaration_warnings`](../../agda-oxide/semantics/elab/options/declaration_warnings.ml)
  in one pass over each block: empty `abstract`, `private`, `instance`,
  `mutual`, `postulate`, `primitive`, `variable`, `field`, and `macro`
  blocks, empty `where` blocks, `private`, `abstract`, and `instance` blocks
  without effect (Agda's `mkPrivate`, `mkAbstract`, and `mkInstance`,
  including `private` in an anonymous where block), `open` and `import` in
  such blocks, hidden generalizable variables, and fixity or syntax
  declarations for names that the block does not declare. A definition
  without a signature counts for `instance` as it does for Agda, which gives
  it a signature. In an `opaque` block outside where blocks, a datatype,
  record, module, or primitive is `NotAffectedByOpaque`, and a block without
  a definition by clauses is `UselessOpaque`.
- `UselessPragma` for an `OPTIONS` pragma after the start of the file, and
  for an `INLINE` or `NOINLINE` pragma whose name is not a function.
  `NotInScope` for an `INLINE` or `NOINLINE` pragma whose name is not in
  scope, and for an unknown head of a `DISPLAY` form. Agda checks nothing
  more of such a form. Where agx does not resolve a pragma as Agda does (a
  display form with a known head, `STATIC`, `COMPILE`, a qualified `INLINE`
  name, `ETA`, and an overlap pragma that it ignores), `--warning=error`
  is refused at the pragma.
- `InstanceArgWithExplicitArg` and `InstanceNoOutputTypeName` for a typed
  instance binder in a function type whose type does not end, under hidden
  and instance binders, in a name or a variable. An unnamed instance
  argument is a function type that Agda does not check. Typed instance
  binders elsewhere refuse `--warning=error`.
- `InstanceWithExplicitArg` and `WrongInstanceDeclaration` when an instance
  declaration is registered.
- `PatternShadowsConstructor` when a clause's variables are named, at its
  leaf or absurd split: a variable written in the clause, not an as-pattern
  name, whose type is a datatype, or a record that allows matching, with a
  constructor of the same name. Agda types the variable under the clause's
  own patterns. The case tree reaches the clause after those splits and
  perhaps after other clauses' splits, which only refine the type. So a type
  that is no such datatype at the leaf is none in Agda either. In a row that
  another clause's split reached (an inexact row), the type may be a datatype
  only because of that split. Pinned Agda 2.8.0 accepts `f false y = y;
  f b x = b` with `x : T b` and `T true` a datatype with constructor `x`.
  There the warning is undecided, as it is for a variable after an absurd
  pattern, which Agda checks and agx never binds.
- `CoverageNoExactSplit` under `--exact-split`. A split marks every row that
  has no constructor, literal, or dot pattern at the split position, as
  Agda's `isTrivialPattern` does at a leaf; a record with eta is split lazily
  and marks nothing. A marked clause used at a leaf is reported once for its
  definition. agx refuses `CATCHALL`.
- `DuplicateUsing`, `UselessHiding`, and `FixityInRenamingModule` when a
  directive is applied.
- `UserWarning` for an imported module's `WARNING_ON_IMPORT`, as
  [decision 0524](0524_warning_on_import.md) records.
- `UnfoldTransparentName` for a name in an unfolding clause that is not
  opaque.

agx rejects, where Agda only warns, a directive that names what the module
does not export (`ModuleDoesntExport`), a clause that no case reaches
(`UnreachableClauses`), a wrong name in an unfolding clause, and an opaque or
abstract definition without a signature. Under `--warning=error` both
reject, so these are decided.

Every other benign warning is undecided.
[`Warning_triggers`](../../agda-oxide/semantics/elab/options/warning_triggers.ml)
names, for each, the syntax around which Agda can raise it: a keyword, a
pragma, an attribute `@`, a dot, instance braces, a literal, or an absurd
pattern. When the module's mode makes such a warning fatal and the source
contains its syntax, the module is refused as `unsupported: --warning=error,
as agx does not decide the warning X`. A dot directly after a name belongs to
a qualified name and is not a mark. A warning that can arise anywhere
(`ShadowingInTelescope`, `UnknownFixityInMixfixDecl`, and
`UnsupportedIndexedMatch` under `--cubical-compatible`) refuses every module
that makes it fatal. Some places are refused through `Session.undecided`:
instance blocks in a datatype or record, which agx does not check as Agda
does; an irrelevant constructor, whose relevance Agda fixes; a literal split
that meets a dot pattern, where Agda's exactness and reachability differ from
agx's case tree; a record built from modules; and the import of a module that has, or imports, a
`WARNING_ON_USAGE` pragma. Warnings that Agda
cannot raise in a module agx checks are decided: those of backends,
libraries, cubical Agda, and refused primitives or options, and
`DeprecationWarning`, which Agda 2.8.0 never raises.
`InversionDepthReached` is treated as decided: Agda raises it only when
injectivity inversion exceeds its depth, in an inversion loop on unsolvable
constraints.

## Evidence

- Pinned Agda 2.8.0 probes fixed the timing: `{-# OPTIONS -Werror -WnoFoo #-}`
  is accepted with a `WarningProblem` warning, while `-Werror` in an earlier
  pragma makes it fatal. `-WnoWarningProblem` later in the same pragma hides
  the warning, so shown warnings follow the final mode.
- A run of agx over the 1,849 modules of Agda's `test/Succeed` compared the
  warnings agx shows with each module's `.warn` file. agx shows no warning
  that Agda does not. With `-Werror` prepended to every module, agx accepts
  none of them: each is refused or rejected.
- Unit tests beside the code: `warnings_test.ml`, `warning_triggers_test.ml`,
  `declaration_warnings_test.ml`, the option and pragma tests, and
  `check_test.ml`, with a positive and a negative case for each class.
- With `--exact-split` prepended, the 436 `test/Succeed` modules that agx
  accepts give the same definitions with `CoverageNoExactSplit` in agx and
  pinned Agda, except `Issue3065`, a literal split that meets a dot pattern,
  which is refused under `--warning=error`.
- [`warnings.agda`](../../agda-oxide/semantics/elab/options/warnings.agda) proves
  that `noerror` makes nothing fatal and that removing an error warning leaves
  the mode unchanged.
  [`warning_triggers.agda`](../../agda-oxide/semantics/elab/options/warning_triggers.agda)
  proves that a module that is not refused can meet no fatal undecided
  warning. [Decision 0542](0542_warning_verdicts.md) proves, for a model
  of the sites where a warning can arise, that agx accepts only what Agda
  accepts and rejects only what Agda rejects or warns about. These are
  specification proofs about models, not about the OCaml code.
- Feature cases now rejected as Agda rejects them: ch07 ex21 and ch25 ex24
  (`CoverageNoExactSplit`), ch13 ex18 (agx rejects the directive), ch15 ex11
  (`UnknownNamesInFixityDecl`), ch20 ex06 (`UselessAbstract`), ch21 ex12
  (`UnfoldTransparentName`), ch21 ex13 (`NotAffectedByOpaque`), ch38 ex20
  (`InstanceWithExplicitArg`), ch41 ex14 (`UselessPragma`), and ch41 ex17
  (`UserWarning`).

## Which warnings reject a module

[`warnings.agda`](../../agda-oxide/semantics/elab/options/warnings.agda) also models
a check as a sequence of option updates and raised warnings, following
`warnings'` in Agda 2.8.0's `TypeChecking/Warnings.hs`. A warning raised
under a mode with `--warning=error` that enables it stops the check. Any
other warning is kept, and a kept error warning rejects the module at the
end, as `classifyWarnings` does. For a fixed mode:

- `rejects-under-error`: under `--warning=error`, when the mode enables every
  error warning (`ErrorsOn`), the module is rejected exactly when it raises
  an enabled warning.
- `rejects-without-error`: without it, exactly when it raises an error
  warning.
- `benign-under-error`, `error-under-error`: a warning is fatal under
  `--warning=error` exactly when it is enabled, and every error warning is.
- `apply-errors-on`: every `-W` update keeps `ErrorsOn`, provided the named
  sets it installs contain the error warnings. Agda's `all`, `warn`, and
  `ignore` do, and `-WnoX` refuses an error warning.

So `--warning=error` keeps the error warnings errors and turns exactly the
enabled benign warnings into errors. The model omits the options that
conform warnings to themselves, such as `--allow-unsolved-metas`, which can
disable error warnings, and which warnings are shown. It is a
specification proof, not a proof about `warnings.ml` or `session.ml`.

The `declaration_warnings_test.ml` case "should reject modules as the
warning rejection model" checks five modules. An empty `postulate` and an
empty `private` block under `-W ignore -WEmptyPostulate` are rejected with
`-Werror` and accepted with one shown warning without it. Under
`-W ignore -Werror` nothing is enabled, so the module is accepted with no
warning. A missing definition, an error warning, is rejected with and
without `-Werror`. Pinned Agda 2.8.0 gives the same five answers. This is a
conformance test on five modules, not a refinement proof.

## Open questions

- ch41 ex11 and ex16 stay refused: agx refuses `NOT_PROJECTION_LIKE`, and
  usage warnings of the module's own `WARNING_ON_USAGE` pragma are not
  decided here. ch27 ex29 needs `POLARITY`, which agx refuses.
- agx rejects some modules that Agda accepts with a warning, such as an
  absurd clause with a right-hand side or a record expression with an unknown
  field. Under `--warning=error` both reject; without it agx is stricter.
