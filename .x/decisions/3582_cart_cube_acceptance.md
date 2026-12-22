# Compare cart-cube with and without rewriting

The manifest enables rewriting. The project has no tracked
library descriptor. Removing the flag admits no new root and
rejects two that pass with it. Count a root if Agda accepts it
under either configuration, as specified by the [coverage
rule](3579_agda_accepted_coverage.md). Keep the full inventory at
four of 63. All four eligible roots pass.

The missing instance at Kan line 149 still prevents a comparison
of later declarations in 56 files. Would a future revision supply
that instance?

See the [measurements](../bench/history/2026_12_22_cart_cube_acceptance/README.md).
