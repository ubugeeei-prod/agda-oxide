# Scope names per inline inversion

Agda 2.8.0 with double checking computes `f 0 ≡ 2` for
`f n with k ← suc n | k ← suc (suc n) = k` and rejects `f 0 ≡ 1`.
It also rejects an earlier binder used in another scrutinee, and two
occurrences of the same binder inside a single pair pattern.

Infer all scrutinees in their shared parent context. For multiple inversions,
walk the patterns from right to left and discard just the bindings shadowed
by a later pattern. Keep the constructor, coverage and dot checks intact.
Ordinary with clauses retain their repeated-variable checks. This checks
all 156 definitions in NonCumulative/Ascribed/Statics/Properties.agda.

See the [control measurements](../bench/history/2026_12_18_inline_inversion_names/README.md).
