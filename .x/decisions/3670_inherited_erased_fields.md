# Copy inherited fields at their declared quantity

A record update in Queue.Bankers at 168:11 copies an erased
invariant from a previous queue. The inherited projection was
checked in the context of the entire record, triggering a runtime
use diagnostic on the record keyword. Check an inherited explicit
field at the same quantity as a written field. Leave the original
record, the other fields and instance resolution unchanged.

Five examples agreed with Agda 2.8.0 with double checking across
all four modes. They exercise updates on variables and computed
records, an explicit erased field, and two invalid transfers to a
runtime field. The workspace check passed 8,831 tests and 477 safe
specifications. Both Equality tactic controls passed. User CPU
rose 0.9% to 3.6% across the four comparisons, with changes in
mean instruction count below 0.2%.

The pinned reference run finished 926 definitions. Can the separate
instance module also check its uses of the queue operations? Count
each file only after verifying all four modes.

See the [control measurements](../bench/history/2026_12_23_inherited_erased_fields/README.md).
