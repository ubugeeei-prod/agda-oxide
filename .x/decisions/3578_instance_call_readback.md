# Collect recursive calls while reading back large instance solutions

When a solved argument captures a large proof, the raw reference
scan can run out before it reaches the selected value. In
Circle.Induction, a second diagnostic scan of more than eight million
nodes also ran out on the first such pair. A stack trace showed
quotation expanding that pair to construct syntax for the call walk.

After an exhausted instance scan, collect group members with the
existing shared call query over the evaluated application. Record
each definition and continue through every argument. Repeated visits
at the same level can reuse a completed traversal. Collection is
idempotent. A flexible head interrupts that query, so keep ordinary
quotation there to find calls in its spine. Leave the retained-call
scan and the original instance witnesses unchanged.

The previous implementation ran out of steps in the application walk
of the new test after spending its first 65,536 steps on an unused
capture. With the same budget all four modes distinguish a discarded
recursive argument from a member reached after the shared proof.
All 104 focused termination cases passed. A diagnostic traversal
collected the two large pairs at a cost of 1,037,513 steps each.
The incremental check with c62e723c9 passed 8,777 tests and
475 safe specifications. The run before that merge still hit the
external memory limit. Which later operation retains the proof?

See the [control measurements](../bench/history/2026_12_22_instance_call_readback/README.md).
