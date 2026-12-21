# 3474. Check the small compact basis construction

The retained rigid map inputs let
`DomainTheory.BasesAndContinuity.CompactBasis` finish under
the normal resource limits. Count the unmodified module after
Agda and all four evaluator runs agreed. Its dependent Scott
locale still reaches the step limit, so it remains outside the
success set. Can we avoid repeated work there? See the
[measurements](../bench/history/2026_12_22_compact_basis/README.md).
