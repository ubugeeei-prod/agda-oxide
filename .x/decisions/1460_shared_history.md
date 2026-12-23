# Share history at a single indexed dispatch

[Per-rule samples](1458_sampled_history.md) charge every reached
entry. Repeating that work for each possible specialization defeats
an index that already knows the only plausible candidate.

Use [Residual_sample.Shared](../../agda-oxide/jit/eval/residual_sample.mli)
when every dispatch reaches a prefix of a fixed order and at most
one candidate can win. Begin with a full miss. Only a direct result
on the current ticket can shorten the prefix. Ignore duplicate or
reentrant completions. Record every actual stop, including between
scheduled probes.

Two bounded Fenwick trees store early dispatch ends and early phase
maxima. Subtract earlier stops from the common ordinal to recover
each slot's own sampling position. Apply the same subtraction to
nonempty starts. Full misses take constant work. An affected lookup
or update costs O(log k) for k alternatives, using O(k) space.
The [model](../../agda-oxide/jit/eval/admission.agda) proves the
subtraction and phase maximum identities. Differential tests compare
the implementation with independent streams through 512 slots.

Price a whole index separately. One lookup serves every alternative.
Use the common clock to sample that cost once and include all setup
in its price. An inactive reader probes on either schedule and
executes once when both agree. A group offer and its members cannot
be added. Use fresh streams for different orders or configurations.

The [projected family experiment](../bench/history/2026_12_15_shared_history/README.md)
uses 31 receiver offsets. In the fixed Woset prefix, sharing reduced
instructions against independent recording by 2.65% with earlier
hooks and 3.35% without. Each offset alone was withheld. Pricing
the group permitted a local trial only without the earlier hooks.
Independent training lost fusions relative to the original single
profile, with no consistent improvement over that profile. Retain
both interfaces. Keep dispatch integration opt-in under TrustedEval
as in sections 14.7 and 22.4 of the dependent JIT language
specification v0.1. Leave RuntimeJIT and the shared evaluator alone.

Can multiple offsets reuse a shape learned on the same head, field
and rigid levels while retaining independent cost histories? How much
of the common price can be calibrated on additional completed checks?
