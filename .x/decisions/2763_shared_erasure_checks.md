# Reuse checked subterms within an inferred erasure solution

Checking the erasure of a metavariable solution revisited shared
arguments as a tree. In Equality this consumed the step budget for
`Univalence-axiom`. Keep completed visits local to one solution.
Start the table on visit 1,024 and cap it at 8,192 entries with
one probe per lookup. Hashing looks at a bounded prefix. Collisions
only replace entries. Keep charging each visit and checking depth.

Require identical values and contexts, the same erasure position
and, for lambdas and constructors, the same expected value. No other
branch inspects the expected type. Operand capture bypasses reuse.
The traversal does not solve metas. Its status can only move from
usable to waiting or to a constraint. A rejection exits before
publication. The [specification](../../agda-oxide/semantics/elab/constraints/metas_erasure.agda)
proves the repeated status update redundant. It does not establish
that the implementation selects the right entries.

Agda 2.8.0 and the checker accept a shared type with a usable final
argument and reject an erased final argument. The metavariable,
instance and elaboration tests passed. All four evaluation modes
checked 1,169 definitions of `Univalence-axiom` with default limits.
The controls compare the change on top of `e05f92ac3` before
integration with concurrent work. The binding tree control took
slightly more user CPU. Both workloads used more peak memory.

See the [control measurements](../bench/history/2026_12_19_shared_erasure_checks/README.md).
