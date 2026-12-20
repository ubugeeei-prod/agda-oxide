# Solve a nested pair index against an earlier endpoint

A term of type `Σ A λ _ → Σ B λ _ → Σ Nat λ m → n ≡ m` depends
on `n`. Replacing `n` with its third projection would introduce a
dependency cycle. Match the projected head against the variable
instead when its receiver depends on that variable or the variable
is outside the flexible range.

Reuse the dependent pair traversal. Require relevant projections of
eta pairs, the same type at the projected index and variable, an
acyclic replacement and a usable solution at the required quantity.
Keep the previous orientation when the variable can be solved
independently.

Agda 2.8.0 under `--safe --without-K --double-check` and the new
checker accept both equation orientations and reject replacing the
conclusion's second endpoint by zero. In Graded Type Theory's
`Substitution/Introductions/Universe.agda`, the split at 119 succeeds.
The implicit argument at 120 remains unresolved.

See the [control measurements](../bench/history/2026_12_21_dependent_pair_endpoint/README.md).
