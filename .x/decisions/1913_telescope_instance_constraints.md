# Instance constraints in generalized telescopes

A module telescope can use the instance it just bound. For example, after
`⦃ _ : Semigroup A ⦄`, checking a later parameter of type `Monoid A` needs
the semigroup for the generalized `A`. The search waits while `A` is open.
It can then compare the local semigroup with global candidates once `A`
stands for a bound variable.

Use the same deferral step for a telescope as for a declaration signature.
The step marks pending searches created since the telescope opened its
metavariables. The existing generalization code freezes the variables and
retries those searches before moving their terms into the new telescope.

The regression uses the resulting `unit` at `Bool` with locally supplied
instances even though a global semigroup is available for `ℕ`. A telescope
with a missing semigroup or two matching locals still fails. Agda 2.8.0
with `--double-check` accepts the positive example and rejects the two
controls. The [package and timing evidence](../bench/history/2026_12_15_telescope_instance_constraints/README.md)
records the whole-file results.
