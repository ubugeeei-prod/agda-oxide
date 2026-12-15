# Reuse nonvariant arguments in one conversion

A nonvariant mask determines which arguments of two stuck applications
can be skipped. It can also affect inversion. The analysis walks the
definition and type, reads solved metas and follows a visible alias
once. The initial [locality profile](0981_cubical_expansion.md) charged
over a million steps to that work in Cubes.Subtypes.

Use the [existing short scope](0984_operand_bounds.md) in cached and
native evaluation. Definitions, telescopes and alias visibility are
fixed during a conversion. Require the same definition id and tree,
an unsealed function, the entry solution count, no rewriting and no
operand capture. The inner analysis that cannot follow another alias
never consults or fills the table. A solve disables both publication
and lookup. An exact rollback restores eligibility. Clear the table
on every exit. Forked evaluators start empty.

Publish a result only after a successful analysis costing more than
one step. Allocate 64 direct slots on the first such result. A hit
costs a step. A collision can only replace another completed analysis.
[Measurements](../bench/history/2026_12_13_cubical_sharing/README.md#argument-dependencies)
compare 16, 64 and 256 slots. Larger tables have diminishing returns.
The value of a different slot mapping across other packages remains open.

[PolarityScope](../../agda-oxide/semantics/core/unify/unify.agda) shows that
an unchanged count implies the original analysis for a fixed environment
when each solve increments the count and rollback restores a prefix.
Agda 2.8.0 with double checking and agx accepted the model. It assumes
the history invariant. [Executable tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
exercise distinct alias policies, visibility, rewriting, capture,
collisions, failures, nested solves and rollback in the implementation.
