# Price the incremental cost of checker specialization

See [decision 1394](1394_jit_package.md) for the current package name
and location. The pricing policy below is independent of that move.

Keep the [EvalJIT library](../../agda-oxide/jit/eval/README.md)
under `agda-oxide/semantics/jit/eval`. Preserve the public
`agx-semantics.eval_jit` and `Eval_jit` names. The library depends on
checker terms and the ordinary evaluator. The user-program JIT, default
checker and production trust policy remain unchanged. The old benchmark
commands extract their pinned source from the old path.

Follow *Demand-driven checking and JIT language specification v0.1*
(2026-12-12, §§14.5–14.7 and 22), [the attribution rule](1014_jit_attribution.md)
and [the rule index experiment](1283_eval_jit_rules.md). Additional
embedding saved 586 MB there but took 1.86% more median wall time.
Observing a legal operation gives no evidence that it will repay its
cost. Separate semantic preparation and the question of whether to
materialize each eligible operation.

## Use a bounded forecast

Take counts for one observed window, a forecast of future windows
and integer prices in one unit. The compiler owns those inputs. The
library holds no clocks, profile history, executable handles or policy
tuned to a particular machine. An unmeasured candidate can be omitted.
Estimate the saving of a hit against the actual alternative, including
the cost of the specialized guard. A miss costs only the extra dispatch
work. Charge marginal setup once. Admit only strictly positive net
savings and expose the first whole window that repays setup. Reject
invalid inputs, ties and overflowing products before emission.

When a caller already plans to generate the containing body, charge
a leaf only for the additional work. Otherwise carry a fixed compilation
and loading cost for the whole batch. Limit selection to at most 512
candidates. Each accepted site occupies one slot. Under an additive cost
model and equal slot weights, taking the largest positive savings
maximizes the total within the limit. Break ties by input order and
return original indices in that order. Deduct gains from the remaining
fixed cost until it is exceeded. An overflowing sum of positive gains
is never needed. The [Agda model](../../agda-oxide/jit/eval/admission.agda)
proves this last comparison over naturals for a given subset. The
implementation tests cover integer bounds, ordering and compact emission.

Count profitable offers and check fixed cost in one pass. If the
entire set fits, gather the positive indices directly in input order.
If it does not fit, rank just those offers and check the smaller
subset against the original charge. The common cases take linear time.
Oversubscribed batches take O(n log n) time at worst. On 512 candidates
with 64 eligible sites and room for all of them, median selection CPU
time dropped from 40.16 to 0.625 µs. When all 512 competed for 64 slots
it changed from 42.00 to 39.80 µs.

Keep the selection machinery outside the execution path. Discard
offers and scatter installed functions back to the original sites.
A forecast cannot override `valid`, a missing or changed solution,
a guard failure, an unsupported operation or a resource error. Reuse
the checker fallback and keep the previous trust boundary. The timed
driver explicitly uses TrustedEval. Differential runs compare values
and budgets on private tables and return ordinary results.

## Evidence and open questions

In the [Woset experiment](../bench/history/2026_12_14_eval_jit_admission/README.md),
a short forecast admitted zero additional operations. A longer forecast
admitted two of 14 candidates, preserved 291 MB of the 586 MB allocation
savings and reduced generated source by 17.80% relative to all 14.
The differential check compared 104,286 results. The wall and CPU
comparisons were unstable and the forced stopping point leaves Woset
incomplete. The subsequent observation run measured about 2.02 million
calls to each selected site. Applying median savings on later inputs
to those counts gives an estimated combined margin of only 2.88 ms
after setup. One site has just 0.24 ms of estimated headroom.

A forecast can overestimate reuse when a solution changes or a check
ends early. The Woset trial assumes no additional misses on stable
leaves and prices them using a prior run of the same workload. Per-site
savings also neglect interactions between shared code, native compiler
costs, branch behavior and the collector. How well do estimates transfer
to fresh inputs or to later revisions? Measure actual misses, learn a
cost for each new shared schedule, and compare whole-check performance
before enabling automatic adoption in the installed checker.
