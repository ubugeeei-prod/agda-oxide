# Reuse helper masks within a polarity walk

The analysis of I in `Ordinals.ArithmeticReflection.framework` visits
the same helpers with different actual arguments throughout a solved
term. A diagnostic run entered the analysis with 90,823,136 steps left
and exhausted them before it returned.

Keep up to 64 completed helper masks within a single polarity walk.
Require the same callee and analysis mode, including the owner of a
recursive branch. Only store a result costing more than eight steps.
Charge one step per hit. An occupied slot with another key triggers
recomputation. Skip reuse during operand capture or rewriting. The
caller still checks how the actual arguments map to its own slots.
Move the two unchanged pruning operations next to the rigid patterns
that need them, retaining their bindings in the variance module.

The regression applies one branch helper in 33 bodies. A permutation
in only the last case must change the answer. Both cases cost fewer
than 220 steps in all four modes. An independent walk of the 34 helper
bodies at each call would already cost over 1,100 steps.

Both release builds still exhaust the default step budget on the pinned
module. Can more of the application traversal itself be shared?

See the [control measurements](../bench/history/2026_12_22_forwarded_helper_masks/README.md).
