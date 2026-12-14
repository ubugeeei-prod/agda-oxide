# Select EvalJIT bodies from repeated guarded demand

[Whole-body admission](1299_eval_jit_batch.md) chose profitable code
given a forecast. The first trial supplied the horizon from outside
the evaluator and priced only three bodies. A fixed horizon could
force compilation on a short check and leave other active sites
unpriced on a longer one.

## Count guarded entries in a private worker

Use [Demand](../../agda-oxide/semantics/jit/eval/demand.mli) when a
guarded interpreter already exists for every candidate. Count a slot
once for each real entry that passes the guard. Exclude calibration
replays, differential checks and failed guards. A miss must have the
same cost before and after publication. Price only the incremental
saving over interpreting that plan and the marginal cost of emitting
its body. Resolve any additional dependencies before admission.

Compare two consecutive windows of equal entry count. Forecast their
per-slot minimum for one more window, rounded down proportionately
if remaining resources impose a smaller bound. The minimum is the
greatest count supported by both observations. It suppresses isolated
bursts. Recent counts alone can track changes more closely. Neither
method can predict that the caller will end the check.

Defer until the projected gain strictly covers both the selected
bodies and the common fee. On deferral, combine the two windows into
the first half of a new observation of twice the width. Per-hit work
uses a dense counter, an integer countdown and no allocation. Retain
two arrays and the immutable prices for at most 512 candidates. Bound
each window by the configured limit and check its square up front so
even the fuel-limited product fits. This gives logarithmically many
decisions before stopping and no trace of individual entries.

A decision authorizes at most one compilation attempt. Detach the
observer on success, failure or exhaustion of the observation budget.
Keep the triggering activation on its original plan. Subsequent calls
enter complete code through the original guard. This follows
`dependent-jit-language-spec-v0.1.md` §§14.3–14.7. The measurements
use a private TrustedEval experiment with separate reference checks.
A price or prediction has no effect on conversion, validity or trust.
Keep native loading, calibration, fuel attribution and promotion out
of the installed checker and the compiler for user programs.

## Evidence and open questions

The [Woset trial](../bench/history/2026_12_14_eval_jit_demand/README.md)
measured all sixteen bodies at two live inputs each. With 16,384
entries per initial window, the first six reviews decline on the
short prefix. On the long prefix, review eight at 4,194,304 entries
selects eight bodies. At that point the sum of absolute per-site
errors divided by the next window's entries is 0.31%, compared with
10.17% using the initial recording and 0.20% using just the latest
half. The chosen set agrees with the best set computed from the next
window's actual counts under the same prices.

The paired long trials save 2,300,727,776 allocated bytes and
1.22–1.86% of counted instructions against interpreting all plans.
Immediate compilation of all bodies wins on those long trials and
loses on both short trials. The paired trials precede an inlining
change that saves about ten instructions per counted hit in a
separate loop. The final long control saves 2.32% against interpreting
all plans and 1.28% against compiling all bodies. The latter reverses
the paired result. Control variation exceeds the expected effect of
inlining. No stable long-run win over immediate compilation is clear.

The [Agda model](../../agda-oxide/semantics/jit/eval/demand.agda)
proves bounds and maximality for the full-window count and the
bound on merging two counters. Native tests cover short horizons,
overflow, saturation of the observation limit, index boundaries and
all 6,561 eight-entry streams over three slots. They do not prove
the predictor's accuracy or refinement of generated code.

Would a second bounded publication for the remaining sites recover
its fee on sustained workloads? The deferred bodies include expensive
parents with low frequency. A follow-up should measure their marginal
benefit with previously promoted children active and account for each
extra load and observation interval.
