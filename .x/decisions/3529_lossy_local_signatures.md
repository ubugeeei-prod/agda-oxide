# Open checked local signatures under lossy unification

Opening a local declaration under the nested clauses of `X` in
`Ordinals/Exponentiation/Taboos.lagda` evaluated the types of earlier
arguments again. Those arguments already occupy slots of the surrounding
context. Reuse the [closed telescope](3079_closed_telescope_domains.md)
operation for local signatures when lossy inference retains calls.
Require a closed starting environment and syntactic Pi binders throughout
the prefix. Keep the existing exclusions and limit of 64 binders.
Termination, refinement and general application still use their previous
policy.

For the depth-eight tree in the session regression, the least successful
reference budget with `--lossy-unification` fell from 13,700 to 6,938
steps. At 8,000 steps all four evaluators exhausted the budget before
the change and checked eight definitions afterward. Keep the unique
inference test at 5,000 steps. Test a short budget, an extra argument
and a wrong equality endpoint under both policies.

The pinned Taboos check still exhausts its default budget. Can the
comparison of products wait for their first fields before expanding
the order proofs? No package count changes here.

See the [control measurements](../bench/history/2026_12_22_lossy_local_signatures/README.md).
