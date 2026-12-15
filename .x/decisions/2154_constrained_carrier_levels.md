# Retry the implicit level of a constrained carrier

[The dependent pair instance](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Sigma/Base.agda#L42)
uses a family `B` whose domain is obtained by an instance projection.
At signature checking time the domain of `B` and the written type `A`
each have a fresh implicit universe level. The equation equating their
types can wait for the projection to compute. Retrying that equation
identifies the domains and exposes a second equation between their
levels. The old pass had already frozen both levels as distinct arguments.

[Partition the variables before freezing](../../agda-oxide/semantics/elab/constraints/generalized_constraints.ml).
Collect open metas mentioned by the pending equations as before. For a
constrained variable of type `Set ℓ`, also retain its direct level meta
when applied to precisely the outer context. Keep the two sets separate
so the scan follows just one dependency. A written variable still becomes
rigid. Leave a composite level, a projected argument and an unrelated
implicit level alone.

The existing retry solves the exposed equation. Filter solved dependencies
before ordering the telescope and retain all remaining obligations.
No step equates levels by printed name. Whether other sort forms need
this dependency check remains open.

[Original files, negative controls and costs](../bench/history/2026_12_16_constrained_carrier_levels/README.md)
