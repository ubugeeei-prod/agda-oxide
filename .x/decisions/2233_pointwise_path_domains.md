# 2233. Let later operands determine pointwise path domains

In [Cubical Mini's function equivalence](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Pi/Properties.agda#L65-L68),
the pointwise inverse proofs apply an overloaded operation inside
nested lambdas. An unknown binder domain can still reveal local
instance fields. Candidate collection must wait. Otherwise checking
the application immediately fails because its second binder depends
on the unresolved modality.

Use the existing postponed lambda check for an unannotated, explicit
binder with a flexible domain and an application body when the
codomain opens to a path at a fresh variable. Preserve the existing
numeral case. The application can now constrain the domain first.
The original lambda still has to check in its saved scope and agree
with the placeholder. Instance resolution, ambiguity checks and
kernel conversion are unchanged.

An unrestricted delay also accepted the example but would delay
ordinary applications whose bodies supply information needed by
other operands. Restrict the change to pointwise paths in cubical mode.
An operator section in `Foundations/HLevel/Closure.agda` at 57:84
still needs a binder before its domain is known.

[Controls and measurements](../bench/history/2026_12_16_pointwise_path_domains/README.md)
