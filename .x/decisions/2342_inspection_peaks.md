# Measure each independent depth peak and reprice partial comparisons

The [previous experiment](2341_partial_spines.md) left two expensive
intervals in Woset Simulation. Nested conversions consumed 69.8 of
70.0 million steps and 67.1 of 68.4 million steps in those intervals
inside read-only inspections. The binder level often stayed fixed
while traversal depth changed.

## Common evaluator

Use the [existing translated depth bound](2260_inspection_depth.md)
for deeper lambda reads during unique inference too. Leave marked
inference on the same-or-shallower rule. Keep the binder level, both
code and environment checks, the monotone replay flag, the original
inspection lifetime and the 256 extra frames for probes. This needs
no generated code or driver state.

Extending reuse alone reduced the cost to inspection 140 but made
interval 130–131 more expensive. The depth bound reached 19,744
at inspection 91. The hard limit was 20,000. A peak translated in
one comparison became the starting bound for unrelated observations.
Repeated translations consumed the entire allowance for deeper reuse.

At entry to an independent record-line scope, start a new measurement
at the end of the current 256-frame block. No retained comparison can
be imported from an earlier scope. Nested scopes share the measurement.
On return or exception, restore the maximum of the local and the
previous bound. Preserve the per-frame hard limit. Isolating each
individual lambda also worked but required extra work and exception
handling on every miss. Keep the outer boundary. The
[model](../../agda-oxide/semantics/core/eval/eval_limits.agda) covers
joining two valid bounds. The executable tests cover the block,
nesting, exceptional return, a one-frame shortfall and changed inputs.

## EvalJIT

In the private TrustedEval driver, keep live observers on the ordinary
path. Allow reuse under a disqualified observer and propagate the
translated peak without raising the hard ceiling. Keep the same
requirements for publication, including the absence of effects and
replay requests. Direct reuse, including graph agreement, remains
inside the logical trusted computing base under §14.7 of the dependent
JIT language specification v0.1.

Reprice the [partial comparison table](../../agda-oxide/jit/eval/partial_spines.ml)
after ordinary lambda reuse. Admit reads from 196,608 steps. This
reduced installations from 4,238 to 1,599. A higher 262,144-step
threshold lost most of the remaining savings. Keep four entries per
bucket. Store both input spines weakly. The previous strong keys
could reach 48,415,769 words from a single table. At that point
15,626,263 words were reachable only from that table relative to the
checker, lambda table and current spines. Other live roots can share
them too. The observations do not estimate exclusive process memory.

## Results and open questions

The [paired measurements](../bench/history/2026_12_17_inspection_peaks/README.md)
show 68.78% fewer module steps through inspection 140 in the ordinary
checker with a progress probe. The separate experimental driver used
58.46% fewer steps than its previous version. At the new depth policy
the partial table still saved 7.09% of steps relative to disabling it.
The two measurement series have different observation sites.

Weak collection can turn a hit into an ordinary comparison and change
the outcome near a step limit. All hits in both replay runs succeeded.
They check the tested inputs and do not prove implementation
refinement. Follow the cost of quotation and memory management past
inspection 209. The early savings alone do not establish a full-module
speedup.
