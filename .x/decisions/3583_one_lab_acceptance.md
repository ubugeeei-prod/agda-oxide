# Trace the pinned 1Lab modules to the primitive sorts

All 763 inputs are either Prim.Type or import it transitively.
With the project descriptor Agda 2.8.0 rejects an option before
checking the source. With the manifest roots and no library
discovery it checks the source and rejects the type universe
binding. The [import paths](../bench/history/2026_12_22_one_lab_acceptance/imports.tsv)
give one direct edge per dependent module.

Under the [coverage rule](3579_agda_accepted_coverage.md), keep
zero successes among 763 inputs and report no percentage for the
empty accepted set. A run with the project's compiler fork would
need separate results. See the
[measurements](../bench/history/2026_12_22_one_lab_acceptance/README.md).
