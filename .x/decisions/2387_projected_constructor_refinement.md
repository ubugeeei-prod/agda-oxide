# Refine projected fields with constructors that have fields

## Context

graded-type-theory's `Definition/LogicalRelation/Properties/Escape.agda`
splits a view whose index is a field of a variable that a pattern bound
to the tail of a record:

```agda
escapeTermEq (Idᵣ ⊩A) t≡u@(_ , _ , t⇒*t′ , u⇒*u′ , _) =
  case ⊩Id≡∷-view-inhabited ⊩A t≡u of λ where
    (rfl₌ lhs≡rhs) → …
```

Unifying the indices gives `rest .fst ≟ rflₙ`, where `rflₙ` is a nullary
constructor of the indexed family `Identityᵃₗ`. Ag2O reported that it
could not decide whether `rfl₌` applies. Agda 2.8.0 accepts the module,
since its unifier eta-expands a record variable that is stuck under
projections and then solves the field.

Two arms of the index unifier were narrower than that:

- `x .f ≟ c` with a nullary constructor `c` went to `solve_first`, which
  only accepts constructors of unindexed datatypes, and did not fall back
  to the general `solve_projection`.
- `x .g .f ≟ v` (a field of a nested eta record) accepted only a nullary
  constructor, a lambda or an earlier sibling as `v`, so `ne t` stayed
  undecided.

## Decision

A nullary constructor of an indexed datatype, or of a record, is now
checked by `solve_projection`, as every other replacement of one
projected field already is. A nested field also accepts a constructor
with fields when it has the field's type (`constructor_fits_field`), the
replacement contains no metavariable, and no free variable of the
replacement depends on the record through its type. These are the checks
`solve_projection` applies to one projection.

## Evidence

`indices_test.ml` has a case "should refine a projected record field with
a constructor that has fields". Agda 2.8.0 accepts each definition and
rejects the final body with `ne t != rfl`, and so does Ag2O. Scratch
controls also cover a constructor parameter that mentions the record.
`Escape.agda` now gets past line 169. It still stops at line 173, an
implicit argument of the `$⟨_⟩_` chain inside the `rfl₌` branch that
feeds `lemma`, a `where` binding without a signature.
