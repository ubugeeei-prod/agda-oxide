# Protect costly subtree bounds within four slots

Keep the [scope and solution rules](0984_operand_bounds.md) of the
ordinary evaluator. The [private EvalJIT rule](1942_private_transport_bounds.md)
works when a solve disabled the shared table. Here the table is live.
Fresh wrappers repeatedly displace completed results from the same bucket.

In [the experiment](../bench/history/2026_12_16_bound_queues/README.md)
separate completed walks by whether their descendants cost at least
64 steps. Use opposite ends of each four-entry bucket. Each class can
borrow the other two slots until needed. Keep the measured bound of
the subtree from zero. Complement that nonnegative integer for the
expensive class and decode only after checking the key by identity.
The original literal sentinel cannot be a published key. The same
capacity, entry tick, depth check and rollback boundaries apply. The
replacement policy changes later work and can move a budget cutoff.

The completed Hexagon input saved 3,852,016 steps. Sn spent 17,306
more. The Simulation prefix saved 257,059 steps. Its construction
experiment instead paid to inspect many environments with no later use.
Retain neither extra operands nor summaries on every lambda. Reconsider
carrying an exact bound where the producer already computed it and the
consumer demonstrably needs it. Would a different split help inputs
dominated by short, repeated captures?

The existing freshness model assumes exact saved contributions.
The collision tests exercise the concrete sign encoding, capacity,
eviction order and 63/64 boundary. They do not establish a refinement
proof of the replacement implementation.
