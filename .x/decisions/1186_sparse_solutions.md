# Share completed reads inside one sparse solution

The [blocked call guard](1185_blocked_reads.md) exposed a later
assignment in Cubical's Woset simulation. Its eight parameters come
from a context of ten. Full-context quotation cannot express this
inverse. A diagnostic counted more than 57 million visits while the
same solution was still under construction.

Use the rotating table from Cubical quotation for one sparse renaming
at a time. The call fixes the target meta, the initial mapping and the
solution store. Under a binder the only extension pairs the next source
level with the next parameter. The same value at the same source level
therefore has the same renaming. The `SparseRead` lemma in
`rename.agda` states this for a fixed read function and modeled
extensions. It does not verify the runtime's identity tests.

Keep ordinary scope, occurrence and projection checks. Do not publish a
result until the node returns. Keep the ordinary depth check and charge
a step on each sparse hit. Skip simple leaves. Start the 1,024 buckets
of eight slots after 4,096 nontrivial entries. Keep the operand capture
and rewriting paths unchanged. The table cannot follow the returned
syntax into another inverse.

A preceding solve can disable the surrounding transport bound cache.
While reading one sparse solution, use a fresh bound table in this case.
Restore the original table and its solution count even on exceptions.
Never re-enable other cached observations through this operation.
The tests include two speculative solutions at the same solve count,
different binder levels and mappings, occurrence failure, capture,
rewriting and exhaustion.

[Measurements](../bench/history/2026_12_14_sparse_solutions/README.md)
include the cost of small reads and a comparison with each optimization
alone. Subsequent use can still expand shared syntax. The next question
is how often a successful comparison itself recurs without any change
to the store or queue.
