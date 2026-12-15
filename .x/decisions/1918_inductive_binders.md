# Project inductive records that allow pattern matching

The [initial binder rule](1435_matchable_binders.md) excluded every
record marked inductive. In graded type theory the Unit witness is an
inductive record with pattern permission and eta disabled. Its lambda
binder should project the fields.

For the additional inductive case require a defined, visible record,
matching permission and an ordinary Set or Setω sort. Use the existing
projection operation, preserving field relevance and the scrutinee.
No equation with a constructor reconstruction is introduced. This
does not add elimination of inductive proofs in Prop.

Agda 2.8.0 and the four evaluator modes agree on twelve probes. Five
accept, covering lambda and let projections of recursive and ordinary
records plus a hidden field. Seven reject, covering missing permission,
reconstruction by reflexivity, coinduction, irrelevance and a split
from Prop into Set. The colocated specification checks the neutral
projection equation. See [the comparison](../bench/history/2026_12_15_inductive_binders/README.md).

Definition.LogicalRelation.Unary passes the binder at line 302.
The separate equality pattern at line 349 also passes with b74129e90.
An implicit argument remains unsolved at line 472, so the module is
outside the confirmed package count.

## Source conformance

The StreamStep example adds seven definitions. Both native CI jobs on
711422e1c reported the stale count of 55. Keep the exact comparison at
62, as observed in all four modes. The fifth shard passes all 31 cases
after updating the inventory.
