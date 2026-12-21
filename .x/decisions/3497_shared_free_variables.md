# Collect shared free variables once per binder depth

Pruning quotes a candidate and collects its free context slots.
In TypeTopology's `DomainTheory.Examples.Ordinals`, a sample after
more than 200 seconds of user CPU showed repeated traversal of shared
applications in `Rename.free_variables`.

The traversal only adds slots. A second visit to the same application
at the same binder depth cannot contribute another slot. Remember
completed applications in a 4,096-entry direct table local to the
query, starting after 512 application visits. The hash selects a slot.
Only physical identity and an equal depth permit reuse. A collision
repeats the walk. No table survives the call. Keep traversal order,
including binder tactics and transport levels, unchanged.

The regression uses one shared tree as both domain and codomain.
The same index must contribute two different slots. Its release suite
runs on both versions and checks the exact order.

The original module remains outside coverage. A diagnostic run with
this traversal progressed into quotation but crossed the external
memory guard. The next question is how to bound the size of the
quoted candidate while preserving pruning decisions.

See the [control measurements](../bench/history/2026_12_22_shared_free_variables/README.md).
