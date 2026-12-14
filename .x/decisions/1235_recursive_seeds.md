# Run a fold's recursive initializer once

A primitive recursion needs its zero clause once, even for input zero.
This makes the clause an ordinary [sequence of calls](1225_sequential_calls.md)
that can precede the fold. During lowering, give the initializer its own
pending calls. Place them after the caller's setup and before the fold.
Reserve distinct registers for results, keep the outer capture of fixed
parameters, and apply the [branch guard](1229_guarded_calls.md) to all
initialization work. A recursive entry can now occur alongside its
helper in the discovery set. Charge the entry itself as a loop.

The existing eight stages, 256 visits and 4,096 successful backedges
are shared, including nested initializers. Only the successor clause
can read the previous answer. A recursive call inside an iteration
would need to resume a running loop and remains unsupported.
The Cranelift bridge and both execution engines are unchanged.

The [model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) relates a metered fold
to the countdown evaluator. It proves that a failed seed stops execution,
that an inactive arm skips both stages and that a successful run spends
the helper's cost plus the number of iterations. Agda 2.8.0 with double
checking and four Ag2O evaluators accepted 229 definitions. All rejected
three mutations that removed either guard or replaced the initial answer
with zero. The correspondence to emitted instructions remains open.

[Measurements and CLI checks](../bench/history/2026_12_14_recursive_seeds/README.md)
cover the selected path and the shared limit.
