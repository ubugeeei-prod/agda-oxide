# Observe the remaining EvalJIT bodies once more

[First-stage demand](1304_eval_jit_demand.md) stops tracking a batch
on its first profitable selection. Continuing to observe the whole
batch would keep charging the most frequent entries for a decision
that can only affect the other plans. Reusing a parent's old price
could count part of a child's saving again.

## Permit one more observation after a successful load

Keep the one-shot interface. Add an optional
[`Demand.follow_up`](../../agda-oxide/semantics/jit/eval/demand.mli).
After complete publication, supply prices measured with the first
selection active and a new publication fee. The worker consumes its
selection once, subtracts all selected widths and compacts eligible
slots in original order. The operation limit applies across both
loads. A changed width, missing price or exhausted budget excludes
the corresponding body. Identity, guards and publication remain
the caller's responsibility. Discard the tracker on compiler failure.

The second observation starts empty. Count only residual eligible
hits, with a direct dense index and the existing zero-allocation
operation. Retain a mapping back to the original slots. There is one
linear compaction, followed by the same bounded sequence of decisions
as before. A final selection cannot start a third observation.

One forecast window keeps the original policy. Allow the caller to
experiment with longer forecasts of sustained demand. Bound the
projection by the configured window limit and remaining entries before
multiplication. Prices pay for both marginal code and the new common
fee. A larger forecast can lead to a loss if demand stops abruptly.

Keep this an EvalJIT experiment under the entry, guard and trust
boundaries of `dependent-jit-language-spec-v0.1.md` §§14.3–14.7.
No publication mechanism, price, horizon or trusted native evaluator
is enabled in the installed checker. RuntimeJIT is unchanged.

## Evidence and open question

In the [Woset replay](../bench/history/2026_12_14_eval_jit_rounds/README.md),
one window declines. Two and four windows both add five bodies to the
initial eight. Four starts earlier and saves 274,936,864 allocated bytes
and 32 minor collections in each order. Total instructions change by
−0.17% and +1.16%. Pricing the measured tail predicts a gain of only
about 0.095% of total instructions. This is insufficient evidence for
enabling an extra publication by default.

The [Agda model](../../agda-oxide/semantics/jit/eval/demand.agda) composes
two ordered selections into a single pass charging each position at
most once. It bounds combined width given a fitting second selection.
The [native tests](../../agda-oxide/semantics/jit/eval/demand_test.ml)
exercise index mapping, consumption, overflow, invalid prices and
budget conservation. The separate private checker compares results
and resource behavior, including a failed second load. Neither the
forecast nor native code refinement is proved.

Can the worker measure the marginal cost of an active parent cheaply
enough to decide when a further load is justified? Repricing offline
for every possible first selection would require exponentially many
tables. A bounded sample of the actual remaining sites would avoid
that growth. Include sampling work in any future comparison.
