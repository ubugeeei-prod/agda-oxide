# Select repeated case bodies during a single path opening

The [paired reader](2266_relation_residual.md) still leaves 41,822,919
steps inside computed path expressions in the 600M Simulation prefix.
Re-entering the same syntax can restart a marker, including during
the subsequent path application. Consume the marker on first entry.
The [corrected accounting](../bench/history/2026_12_16_path_steps/README.md)
balances every opening individually. Within these expressions,
3,431,938 outermost repeats match a prior completed body on callee,
body, environment values and surplus arguments. They cover 12,484,114
steps before admission checks.

## Decision

Use [`Path_calls`](../../agda-oxide/jit/eval/path_calls.mli) in the
private TrustedEval driver after earlier rules. The current inspection
reveals which case bodies actually repeat at identical inputs.
Sample a full opening every 128 openings. Select only callees seen
to reuse a result costing at least three steps. This is a bounded
selection heuristic, separate from the existing residual admission
policy and from the processor's normal dispatch.

A selected number cannot authorize a result. Each opening builds
fresh witnesses. Require native unique inference, a fixed owner and
solution state, the actual body, the demand depth and the values in
all environment cells. Exclude surplus arguments, suspended inputs,
operand capture, rewriting and line reading. Use 64 direct slots,
with at most 32 input cells per comparison. Clear values, environments
and the owner on both exits. Discard the profile on rollback.
The [lossy table](2269_solution_scope.md) has a different lifetime
and comparison cost. It remains independent of this experiment.

Keep the Glue observer available. Borrowing its flag for every
candidate suppressed 308,924 earlier hits. Sampling reduced the loss
to 3,094. An independent counter now vetoes a capture and its callers
on stateful operations without blocking Glue. Propagate the peak of
nested hits. Charge the saved fuel and guard the translated depth
before reuse. When a budget is too small, let ordinary evaluation
report the failure at the original step.

## Evidence and limits

All 797,700 reused results on the long prefix agreed with evaluation
without this rule, including 9,505,252 debited steps. The earlier
Glue totals matched. Instructions fell 1.30% and cumulative allocation
fell 2.78% across the process. Short-prefix peak RSS rose 2.80%.
The completed controls had zero activations and small instruction
regressions. The normal checker and RuntimeJIT have no new hooks.

The [model](../../agda-oxide/jit/eval/path_calls.agda) proves replay
for completed pure results under input equality and budget witnesses.
The [native tests](../../agda-oxide/jit/eval/path_calls_test.ml)
and full hit audit exercise separate implementation obligations.
The model assumes the effect and peak witnesses. Keep the hook in
the experimental driver. Can a parent observer accept a child's
veto and peak without losing either observation? Existing observers
exclude 8,198 of the 52,330 measured openings.
