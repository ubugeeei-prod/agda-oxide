# Bind generalized levels before choosing an instance

In Cubical Mini's Data.Empty.Properties the type of a function into
the empty type comes from an instance projection. Its domain X has an
implicit level u. Solving the instance first could tie u to a later
candidate argument and leave a level hole depending on X. It could
also specialize the entire signature to level zero if the only
candidate required Set.

When only level dependencies are held and a relevant instance from
this signature is waiting, retry postponed equations first. Freeze
the remaining generalized parameters before resuming the ordinary
declaration checks. Keep the previous order for pending constructors
and non-level dependencies. Skipping the second retry changed a
missing dependent instance diagnostic into an unsolved constraint.

Agda 2.8.0 accepts the polymorphic instance and the concrete use at
Set, and rejects the level-zero instance at a generalized level.
The regression covers all three cases. The generalization, metas,
instances, expression and unification suites passed locally.

[Package results and control measurements](../bench/history/2026_12_19_generalized_notation_levels/README.md)
