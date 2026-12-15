# Generalization differential

The proof lane looks for wrong acceptances with generated programs that are
compared against pinned Agda 2.8.0. This record covers declarations over
generalized variables.

## What is tested

The "generalization differential" case in
[`generalization_test.ml`](../../agda-oxide/semantics/elab/constraints/generalization_test.ml)
generates 1,500 modules from seed 1. Each declares `Vec` and the variables
`A B : Set`, `n m : ℕ`, `xs : Vec A n`, and `f : A → B`. The last two
depend on other variables. Then come one to four declarations from
thirteen templates. One time in four, the template has one mistake:

- a function over `A`, a head of `Vec A (suc n)`, and `xs ≡ xs`;
- a generalized argument bound by name (`{n = k}`, or the wrong `{m = k}`),
  sometimes instantiated by name in a later `refl` proof;
- append with the index `n + m`, or the wrong `m + n`;
- a data type whose constructors generalize, and a proof by induction into
  it, or into a wrong index;
- a variable used in a body rather than a signature, which Agda refuses
  with `GeneralizeNotSupportedHere`;
- an explicit `{B : Set}` binder that shadows the variable;
- a postulate over two type variables used by a function, or with an
  index the clause cannot meet;
- a type that mentions `f`, and `f` used in a body;
- generalized arguments bound by position, in declaration order or
  swapped;
- a field of a record in `Set₁` and an argument of a constructor of a data
  type in `Set₁`, of type `Set` or of the variable `A`. Agda accepts both.

Pinned Agda 2.8.0 accepts 1,097 cases and rejects 403, with
`UnequalTerms`, `GeneralizeNotSupportedHere`, and `WrongHidingInLHS`. agx
agrees on every case. The test pins the verdicts and the digest of the
sources. `AGX_GENERALIZATION_DUMP`, `AGX_GENERALIZATION_SEED`, and
`AGX_GENERALIZATION_COUNT` write the cases of another seed to a directory
with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover level variables, variables with instance arguments, generalization in
module telescopes, or metavariables in variable types.
