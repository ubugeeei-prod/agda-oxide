# Resolve configuration witnesses without discarding residual equations

After [determining omitted parameters](1447_local_families.md), a class
could still be stuck on a projection from a generalized variable.
Count a frozen parameter as rigid only when it belongs to the active
generalization. Local instance selection still compares candidates
and checks ambiguity and scope. This advances Graded/Modality/Morphism/Configuration
past lines 136 and 528. At line 859 a family under a rigid type
constructor needs projection metadata during scope restriction.
Supply it on the existing postponed retry path. The original equation
must still discharge.

For the extended modality an empty unfolding list is legal. Preserve
it in the syntax tree even at the end of an opaque block. It reveals
no earlier definitions. Agda 2.8.0 and all four evaluators accepted
empty and repeated lists, warned about an ineffective block, and
rejected a missing signature. Agda reports unsolved metas in the last
case. The parser and declaration tests passed, including a negative
that tries to use a sealed equation. K-allowed now reaches the default
resource limit and earns no credit.

See the [controls and original sources](../bench/history/2026_12_15_configuration_families/README.md).
