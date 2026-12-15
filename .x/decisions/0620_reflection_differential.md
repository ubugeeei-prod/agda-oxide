# Reflection differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers macros, `unquote`, `unquoteDecl`, and `unquoteDef`. These
are where the reflection lane recently fixed two wrong acceptances
(1db4ebd5, c7ba5c74).

## What is tested

The "reflection differential" case in
[`metaprograms_test.ml`](../../agda-oxide/semantics/elab/reflection/metaprograms_test.ml)
generates 3,000 modules from seed 1. Each declares ten macros over
`Agda.Builtin.Reflection`: a constant, the identity on a quoted term,
`suc` of a quoted term, a macro with a `ℕ` argument that is not quoted, a
failing macro, `catchTC` around an ill-typed solution, `normalise`,
`reduce`, a reflected lambda, and `inferType` with `checkType`. Then come
one to four uses from eighteen templates. One time in four, the template
has one mistake:

- a macro solution at `ℕ`. The mistake uses it at `Bool`, gives the
  unquoted argument `true`, or calls the failing macro;
- an equation about the result of `sucM 4`, `catchM`, `normM (2 + 3)`,
  `reduceM (2 * 3)`, `lamM 4`, or `idM suc 3`, where a macro applied to
  extra arguments checks them against the rest of the type. The mistake
  states a wrong value;
- `unquote` of a literal, of `con (quote suc) …`, and of a lambda that
  inserts a hidden lambda (decision 0596). The mistake unquotes a
  string, uses `def` for a constructor (`ConInsteadOfDef`), or states the
  inserted variable's value;
- `unquoteDecl` with `declareDef` and `defineFun`, and `unquoteDef` of an
  identity clause with a telescope and a variable pattern. The mistake
  states a wrong value or defines a clause whose right side is a string;
- `quoteTerm (suc zero)` and `quoteTerm 2`, compared with their reflected
  forms. The mistake uses a literal for `suc zero`, or `3`;
- the identity macro on `λ x → x` at `{A : Set} → A → A`, which both leave
  with an unsolved metavariable.

Pinned Agda 2.8.0 accepts 1,587 cases and rejects 1,413. The rejections
are `UnequalTerms`, `UnsolvedMetaVariables`, `ConInsteadOfDef`, and the
`typeError` of the failing macro. agx agrees on every case. A draft run
with `vArg` missing from scope had every case rejected by both, so the
prelude defines it as a pattern synonym.

The test pins the verdicts and the digest of the sources.
`AGX_REFLECTION_DUMP`, `AGX_REFLECTION_SEED`, and
`AGX_REFLECTION_COUNT` write the cases of another seed to a directory with
agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover `quoteTC`, `getDefinition`, `withNormalisation`, tactic arguments,
or `unquoteDecl data`.
