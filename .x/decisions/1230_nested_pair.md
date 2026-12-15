# 1230. Invert two projections of a nested eta pair

At line 176 of Cubical f92da774's `Experiments/Poset.agda`, the level
of `isMonotonic` remains open after splitting two structures. The
first postponed equation has this shape.

```text
?m (A , (r , p)) (B , (s , q)) ℓ₀ ℓ₁ ℓ₀′ ℓ₁′ = ℓ₀ ⊔ ℓ₁ ⊔ ℓ₁′
```

Both levels and pairs are arguments of the same metavariable. The
solution needs only the levels, but inversion first has to account
for both pairs. The next occurrence in `isAMonotonicEqv` also needs
the level of the target carrier. Supplying both levels explicitly
let the previous checker finish the file.

Extend [Rename.invert_fields](../../agda-oxide/semantics/core/rename/rename.ml)
by one layer. The containing argument must be a fully applied eta
record with relevant fields. Only a defined binary record may use
the new encoding. A field can contain the same constructor applied
to two distinct bare variables that do not already occur in the
inverse, directly or through projections. Continue to check the
remaining arguments against the updated map. Require the number of
fields to match the declaration before assigning field positions.
This prevents an extra field from being read as a nested projection.

Direct positions in a pair are 0 and 1. Positions 2 through 5 mean
`2 + 2 * outer + inner`. Read the chosen outer field first, then
the inner field using the same record's projection table. A larger
record keeps its original numbering. Both path lengths use the
existing borrowed inverse and the same occurrence and scope checks.
Inverting distinct record constructors or a third layer is open.

[NestedPair and NestedLevels](../../agda-oxide/semantics/core/rename/rename.agda)
prove reconstruction using four inferred selectors and check an
inferred universe for a function between two carriers. They specify
the Agda computations. [Unification tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
exercise the executable inverse, including the refusal cases.

[Oracle checks and measurements](../bench/history/2026_12_14_nested_pair/README.md)
