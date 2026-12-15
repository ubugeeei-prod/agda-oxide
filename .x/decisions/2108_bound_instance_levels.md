# Retry a bound candidate's equations after solving its parameters

A type class can take a level such as `lsuc a ⊔ lsuc b` before it
takes a carrier with parameters `a` and `b`. During an instance trial
the level comparison can wait for a parameter that the carrier comparison
then solves. A signature with generalized variables exposed the bug.
The bound search discarded the trial even though its remaining level
equation was now decidable. Spelling out the binders already worked.

After a bound trial assigns a metavariable and adds constraints, retry
only the new prefix of the equation queue. Require that prefix to settle.
Restore the exact old queue on success, so the ordinary trial mechanism
can recognize a complete comparison. On failure the trial rolls back
the queue and assignments. Existing constraints still use the normal
blocker checks. A search outside the bound context can continue to wait.

The [package replays and controls](../bench/history/2026_12_16_bound_instance_levels/README.md)
include missing and ambiguous instances. Functor composition still
fails while resolving nested uses of the overloaded functor map.
Whether further progress requires a different ordering of those goals
remains open.
