# Postpone a where helper whose split waits for its signature

The playground lanes found that Ag2O rejected this helper with
`cannot decide whether the constructor here applies: y occurs in
_17 A x y m` ([decision 1296](1296_playground_examples.md), difference 2).
Agda 2.8.0 accepts it:

```agda
first : {A : Set} {x y : A} → x ∈ y ∷ [] → x ∈ y ∷ []
first {y = y} m = go m
  where
    go : _ ∈ y ∷ [] → _ ∈ y ∷ []
    go here = here
    go (there ())
```

The element `_` is a parameter of `_∈_`, so matching `here` needs
`_ ≟ y`, which neither checker can decide while the metavariable is
open. Agda's `checkFunDef` catches the stuck split
(`catchIlltypedPatternBlockedOnMeta`), marks the helper blocked and adds
a `CheckFunDef` constraint. The enclosing right-hand side `go m` then
solves `_ := x`, and the constraint checks the clauses again.

Ag2O already postpones a definition whose split is stuck, and checks it
again after the enclosing use: a where block hands that use to
`declarations_hiding` as `before_retry`. Postponement was only allowed
inside an open top-level mutual block, or for a helper whose whole type
was unknown.

## Decision

[`Definitions.define_function`](../../agda-oxide/semantics/elab/clauses/definitions.ml)
also postpones a helper of a local block that defers its types, when its
signature still has open metavariables and the split is stuck. This holds
outside compile-time and shadowing contexts and outside field groups,
the conditions that the unknown-type case already uses. The absurd clauses,
which are checked alone from the root of the definition, let the same
stuck split escape. After the use, the final retry checks the clauses
without postponement. An undecided split is still an error there, and an
unsolved signature metavariable is still reported. Ag2O never accepts the
helper unchecked.

## Evidence

[`definitions_test`](../../agda-oxide/semantics/elab/clauses/definitions_test.ml)
accepts the example. It rejects two variants, as Agda 2.8.0 does. With
`y ∷ z ∷ []` the absurd pattern is not absurd. Agda reports
`ShouldBeEmpty` and Ag2O reports `the constructor here applies`. With a
body that does not use `go`, Agda reports the unsolved `CheckFunDef`
constraint and Ag2O the undecided split. The elab, core and check suites
and the owned fixtures pass. On 150 Cubical f92da774 files that pass on
`main`, the first output line is identical before and after.
