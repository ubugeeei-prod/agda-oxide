# 2883. Reuse polarity for completed field groups

[The sheaf comparison](2882_sheaf_comparison.md) exposed the cost of
examining every field on each application. Checking argument graphs
first still took 101 billion instructions on Extension. Reuse the
shared parameter mask once the owner and all helpers are below the
completed group boundary. New metavariables cannot occur in the
completed group.

Keep eight direct slots per evaluation scope. Recheck visibility and
rewrite guards before lookup. Require the owner, its actual case tree
and the retraction count to agree. A rollback or withheld definition
invalidates the evidence. Skip capture, line reading and rewriting,
and retain only walks costing more than 64 steps. A hit costs one tick.
An executable test checks cold, pending, repeated and withdrawn groups.
Reuse for groups still being elaborated remains open. See the
[measurements](../bench/history/2026_12_20_cubical_completed_fields/README.md).
