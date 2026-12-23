# Keep family calls in inferred types

The [inferred type change](../../../decisions/3711_inferred_family_calls.md) checks CommAlgebra.AsModule.Properties of Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f, which seven other additions under
CommAlgebra.AsModule accompany. CommRing.Quotient.IdealSum and
Homotopy.Serre.LastMinuteLemmas.FinLemmas pass on the same build; the changes
that fixed those two were not isolated.

[Fresh release processes](integration.tsv) checked the [inputs](sources.sha256)
in all four modes with one job each, compact diagnostics, `--include .` and
the default budgets. Twelve ran at once, so the wall times are upper bounds
and not a comparison between modes.

The ten [additions](additions.txt) move the [previous 1,056](../2026_12_20_cubical_ordinal/checked.txt)
to [1,066 of 1,257](checked.txt) (84.81%). All 1,056 earlier files were
checked again with this change in the default mode and passed. That run
preceded a rebase onto 3df54f640; the ten additions and the native tests
ran after it.

Agda 2.8.0 accepts all ten files. With `--double-check` it stops in
Cubical's own Foundations.Prelude at 588.39 (ShouldBePath), before reaching
any of them, so the oracle ran without that option.
