# Inferring local aliases of projections

In TypeTopology's `Groups.Cokernel`, the local definition
`is-hom-u : _` aliases `pr₂ i`. Its result can reduce without inspecting
either hidden operand. Inserting arguments and then unifying the result
cannot determine those operands, even after abstracting over the inferred
parameters.

Infer the complete application at the clause leaf when an unpatterned
local alias projects a field of a local variable and owns the deferred
target. Unify the inferred type with that target and keep the inferred
term. Ordinary name resolution, argument checking and final constraint
checks still apply. Explicit telescopes continue through checking mode.

Agda 2.8.0 with double checking and the release checker agree on five
probes. Both dependent and constant results work. Swapped operands,
a Boolean operand and an explicitly typed constant-result alias with
undetermined arguments fail. The definitions, metas, level differential,
expression and unification suites passed 633 cases.

See the [control measurements](../bench/history/2026_12_18_projected_aliases/README.md).
