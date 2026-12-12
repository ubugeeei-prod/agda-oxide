# Recover dependent projection types from the refined record

Matching `refl` against `fst x ≡ fst y` leaves the second projection
of each pair available as a neutral term. In a family `A`, the type of
`snd y` then uses the refined first projection. Reconstructing the
original rigid head during implicit argument checking made it read
`A (fst y)` when the clause expected `A (fst x)`.

For a rigid head whose first elimination is a projection, read the
record from the current context. The existing projection checker
instantiates the constructor telescope with that record's earlier
fields. Keep ordinary function spines unchanged and return the stored
type immediately for a bare variable. The additional lookup is bounded
by context depth. This change neither solves equations nor rewrites
the original binder telescope.

The `RefinedPair` example in `session.agda` passes Agda 2.8.0 with
`--safe --double-check` and passes agx. Both checkers accept the
implicit and explicit arguments after matching `refl`. Both reject
an unsplit equality proof and reject swapped second projections.
The baseline accepted the explicit version but rejected the inferred
one.

At standard library revision `2a5a0dec0`, three roots previously stopped
at `Data.Product.Function.Dependent.Setoid` line 81. The following
definition counts now check in agx.

| Root under `Data.Product.Function.Dependent` | Definitions |
| --- | ---: |
| `Setoid` | 45 |
| `Setoid.WithK` | 0 |
| `Propositional.WithK` | 2 |

[Paired checks of dependent projections](../bench/history/2026_12_13_refined_projection_types/README.md)
