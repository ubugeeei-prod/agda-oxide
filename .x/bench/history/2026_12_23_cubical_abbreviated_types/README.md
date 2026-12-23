# Settle instances before comparing abbreviated types

The [instance change](../../../decisions/3767_abbreviated_type_instances.md) checks Algebra.GradedRing.DirectSumFun of Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f and three files that import it.

[Fresh release processes](integration.tsv) checked the [inputs](sources.sha256)
in all four modes with one job each, compact diagnostics, `--include .` and
the default budgets. Twelve ran at once, so the wall times are upper bounds
and not a comparison between modes.

The four [additions](additions.txt) move the [previous 1,066](../2026_12_23_cubical_family_calls/checked.txt)
to [1,070 of 1,257](checked.txt) (85.12%). All 1,066 earlier files were
checked again with this change in the default mode and passed. Three of them,
Algebra.AbGroup.FinitePresentation, Algebra.AbGroup.Instances.FreeAbGroup
and CW.Instances.Empty, first reached the 400-second limit on an overloaded
machine and passed when run again with fewer processes. These runs preceded
the final rebase.

Agda 2.8.0 accepts all four files. As before, it ran without
`--double-check`, which stops in Cubical's own Foundations.Prelude.
