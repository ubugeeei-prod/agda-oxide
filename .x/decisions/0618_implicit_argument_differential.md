# Implicit argument differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers the insertion of implicit arguments and lambdas, and named
implicit arguments in applications, lambdas, and left-hand sides.

## What is tested

The "implicit argument differential" case in
[`binders_test.ml`](../../agda-oxide/semantics/elab/expressions/binders_test.ml)
generates 3,000 modules from seed 1. Each declares `Vec` and functions
with implicit arguments before, between, and after explicit ones. Then
come one to four uses from twenty templates. One time in four, the
template has one mistake:

- `id' {ℕ} 3`, `id' {A = ℕ} 3`, and `(λ {A : Set} (x : A) → x) {ℕ} 3`. The
  mistake gives `Bool`;
- `const' {B = Bool}`. The mistake names `B` at the wrong type or names a
  `C` that does not exist. Named arguments out of declaration order
  (`{B = Bool} {A = ℕ}`), which Agda refuses;
- `k3 {a = 1} {b = 2} {c = 1}` and `k3 {_} {b = 2} {c = 1}`. The mistake
  names `d`;
- named lambda binders `λ {n = k} v → k` and named left-hand-side patterns
  `g {n = k} _ = k`. The mistake names `m`;
- `h 1 {2}` for `h : ℕ → {n : ℕ} → ℕ`. The mistake writes `h {2} 1`;
- an inserted hidden lambda for `λ x → x` at `{A : Set} → A → A`. The
  mistake binds a hidden `B` too many, or binds `{n}` after an explicit
  argument;
- a hidden constructor argument `cons {_} {0}` and `cons {n = 0}`, at the
  wrong index or name in the mistake;
- `replicate _ 0`, `head`, `len {n = 2}`, and `map' {B = ℕ}`, at the wrong
  length in the mistake;
- `useId id'` for a polymorphic argument. The mistake passes
  `λ x → x + 1`;
- `g {_} = 0`. The mistake has a second hidden pattern.

Pinned Agda 2.8.0 accepts 1,442 cases and rejects 1,558. The rejections
are `UnequalTerms`, `WrongHidingInApplication`, `WrongHidingInLambda`,
`WrongNamedArgument`, `WrongHidingInLHS`, `UnsolvedMetaVariables`, and
`CannotEliminateWithPattern`. agx agrees on every case. A draft run of
300 cases also agreed. Agda also refuses some intended right variants:
`t = λ {n} _ → n` at `{n : ℕ} → Vec ℕ n → ℕ`, where the clause `t = …`
already binds the hidden argument. agx agrees on those as well.

The test pins the verdicts and the digest of the sources.
`AGX_IMPLICIT_DUMP`, `AGX_IMPLICIT_SEED`, and `AGX_IMPLICIT_COUNT` write
the cases of another seed to a directory with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover instance arguments, implicit arguments of record fields and
copatterns, or `{{…}}` named instance arguments.
