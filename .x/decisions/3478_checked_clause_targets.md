# Keep family applications in checked clause targets

When reusing a checked clause at a refined leaf, ordinary readback
expanded the two maps in a pointwise equality. In TypeTopology's
`Ordinals.Exponentiation.RelatingConstructions`, this expanded an
ordinal simulation and its proof during substitution. A profiled run
was stopped above 3.5 GiB RSS inside target readback.

Use signature readback for the checked target outside cubical paths.
It retains family calls during lossy inference, checks scope and falls
back to ordinary readback on escaping arguments. Keep ordinary readback
for the argument values. Substitute into the leaf environment and check
both arguments and target for convertibility. An unmatched leaf still
checks its right-hand side independently.

Agda 2.8.0 and the checker accept the reused Boolean equality and
reject the incorrect right endpoint. With the patch the ordinal example
reaches the separate congruence mismatch at line 550, with peak RSS
756,793,344 bytes. It remains outside the coverage ledger.

See the [control measurements](../bench/history/2026_12_22_checked_clause_targets/README.md).
