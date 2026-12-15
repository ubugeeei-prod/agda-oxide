# Use live closure slots to open a transport line

The [earlier bound traversal](0904_applied_field_transport.md) skips
completed shared subtrees. A closure also captures slots its body cannot
read. For ordinary and projected transport in cached and native evaluation,
collect the free slots of the body under one binder. Descend through
domains, codomains, projections, sort levels and all supplied operands,
including meta arguments. Use a nonnegative machine integer as a mask.
A tactic, an out-of-range slot or more than 64 syntax nodes selects the
whole environment. Never store a computed bound across calls. Visit
current solutions again, and keep the full traversal during rewriting,
operand capture and semantic uniformity tests.

Every visited value still consumes a step and checks depth. Per closure
the guard reads at most 64 syntax nodes and skips at most one word of
slots before descending or stopping. Its estimate concerns only the
fresh point of the family being opened. The [TransportScope model](../../agda-oxide/semantics/core/eval/eval.agda)
proves the bound is fresh given accurate live-slot information. The
[executable tests](../../agda-oxide/semantics/core/eval/eval_test.ml) cover
nested binders, projection, universe, tactics, metas and both limits.
Agda 2.8.0 with double checking and agx checked the model. The native
checker passed the 144 previously accepted Cubical v0.9 roots.

[Time, allocation and limits](../bench/history/2026_12_13_cubical_demand/README.md#live-transport-slots)
improve on Slice.Base and Isomorphism. More work fits in the same step
budget on the still incomplete upstream Woset case, with higher total
allocation and peak RSS. Charging all syntax probes shortened this
failure but increased steps on successful roots. Repeatedly opening the
same line may still dominate. No persistent value cache was added.
