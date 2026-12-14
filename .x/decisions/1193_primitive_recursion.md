# Evaluate unary primitive recursion from the base case

A checked factorial multiplies its recursive result by the successor.
The tail-call path cannot discard the pending multiplication. For a
single exhaustive natural split with no index refinements, start from
the zero clause and compute successive answers in ascending order.
The existing bounded loop carries the remaining count, the index k
and the answer at k. Parallel assignment preserves the old tuple
until every new argument is available.

Only a call to the current unary function on the exact predecessor
register in the successor clause may read the answer. Multiple uses
share that register. The seed cannot call the function. Keep the
earlier-definition rule for ordinary helpers, the direct entry
wrapper restriction and the existing traversal budget. Direct tail
calls still use the decreasing-argument check. Whether to admit
nested splits while preserving the selected overflow path remains open.

The portable evaluator, Cranelift JIT, object emitter and CLIF dump all
consume the same plan. Keep the [loop budget](1190_bounded_unary_loops.md)
per input. Overflow during the first step beyond that budget takes
precedence over exhaustion. No later step runs.

In the [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda),
`bottom-up-preserves` proves agreement with the recurrence when the
budget suffices. `bottom-up-short` describes the observable prefix
when it does not. Both assume the supplied seed and step traces.
The correspondence between OxCaml lowering, generated code and the
model remains open.

[Native tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) and
[CLI tests](../../agda-oxide/bin/agx_test.ml) exercise the real paths.
[Measurements](../bench/history/2026_12_14_primitive_recursion/README.md)
compare equal triangular numbers and record the cost of preparing an
existing tail loop.
