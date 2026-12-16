# Six Cubical modules importing abelian groups

The [six additions](additions.txt) bring the [cumulative lower bound](checked.txt)
to 841 of 1,257 modules (66.91%). The [previous 835](../2026_12_16_stuck_spines/checked.txt)
and the additions are disjoint. The inputs are from unmodified Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. Each [source digest](sources.sha256)
was checked in that checkout. Agda 2.8.0 accepted all six in a private
copy using `agda --no-default-libraries`.

Use the [stuck spine protocol](../2026_12_16_stuck_spines/README.md),
a release build and default limits. Each row in the
[measurement table](integration.tsv) represents a separate process.
The first four inputs used ee367eb7e with the evaluator from
[2281](../../../decisions/2281_stuck_spines.md). The final two used
6d86c2fa2, including the concurrent change to codomain levels.
The latter also checked the first four inputs again in reference mode.

Ring.Properties and ChainComplex.Base still exhausted their budgets.
CommRing.Univalence stopped at the inline constructor check. These
inputs do not contribute to the new total.
