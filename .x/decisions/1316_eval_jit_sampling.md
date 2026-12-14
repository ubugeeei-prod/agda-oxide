# Sample the EvalJIT follow-up before generating code

The [second publication](1311_eval_jit_follow_up.md) priced the remaining
plans with a table calibrated for one particular set of selected callees.
Preparing such a table for each possible subset requires exponentially
many combinations. The native version of a remaining caller is unavailable
when deciding whether to pay for it.

## Estimate the effect of the active callees

Keep one prior per body. Offer an optional
[`Demand.Sampling`](../../agda-oxide/semantics/jit/eval/demand.mli)
review on the follow-up. Wait until demand at the prior prices would
fit the operation budget and cover both marginal and common costs. Compare
the interpreted parent on two isolated inputs with identical state. Run
its nested calls first as plans and then with the published code active.
Alternate evaluation order across three pairs and keep the median
proportional discount, capped at the prior.

This estimates how much work remains in the caller. It assumes the
removable part of that work shrinks proportionally. Savings from an
unbuilt native parent remain unknown. Nested evaluation can get cheaper
while the parent's dispatch overhead stays almost constant.

## Spend probes where a price can change the decision

Support two experiment policies. `All` probes every provisional winner.
`Pivotal` probes only winners whose individual removal would leave the
selected set unable to cover its fee. Compute the exact margin with
`Score` once and test each net gain against it. This is a linear scan.
It omits interactions between simultaneous errors and opportunities
to replace a winner with an unselected candidate.

Bound nominations and the number of eligible hits spent waiting. Keep
the first publication active. Charge all pairs once to the common fee,
reduce the horizon by elapsed hits, and rescore only the provisional
winners. Missing or invalid samples and overflows in accumulated cost
terminate the attempt. Only arithmetic and bounded worker state live
in the library. The private evaluator owns replay, counters and code
loading. This follows the evaluator boundary in
`dependent-jit-language-spec-v0.1.md` §§14.3–14.7. It changes neither
the installed checker's trust configuration nor RuntimeJIT.

## Evidence and limits

In the [Woset experiment](../bench/history/2026_12_14_eval_jit_sampling/README.md),
only one of five provisional winners was pivotal. Three pairs cost
about eight million instructions. Relative to the earlier conditional
calibration, the forecast-weighted absolute discrepancy fell from
99.24 million instructions at prior prices to 14.41 million. Sampling
all five increased it to 110.20 million. All three policies chose the
same five bodies, and the unsampled control needed no probes. Keep
the policy opt-in. A workload with a different first selection is
needed to test how well the proportional rule generalizes.

The [Agda model](../../agda-oxide/semantics/jit/eval/demand.agda)
equates the margin test with individual removal, including ties, and
bounds the width of a retained subsequence. Native tests also exercise
the state transitions, exact carry arithmetic and resource limits.
The model does not establish the prediction's accuracy, isolation of
the trial evaluator or refinement of generated code.
