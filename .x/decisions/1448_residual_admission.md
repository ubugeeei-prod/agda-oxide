# Price EvalJIT against work that earlier rules still leave

[Projected family fusion](1445_inspection_costs.md#fuse-a-projected-family-only-on-observed-inputs)
saved work in isolation. With transport active the same rule would
still succeed on most attempted guards but reach far fewer useful
openings. A forecast based only on guard success can allocate the
same saving twice.

Use [Admission.Residual](../../agda-oxide/jit/eval/admission.mli) to
observe actual dispatches with the earlier rules installed. A reached
dispatch rejected by a cheap filter costs one miss. A subtree skipped
by an earlier hit pays nothing here. Credit only normally completed
work removed by this rule. Reserve before calling the candidate.
Another entry cancels an outstanding ticket, even across a window
boundary. This may underestimate useful work but cannot inflate the
estimate with a late or repeated return.

Price one next window. Precompute the minimum profitable hit count
with the existing overflow-checked estimate. Require two consecutive
full windows above break-even. Drop on the first loss. This costs
constant space per rule and O(log width) preparation once per policy.
The entry and credit operations have checked zero-allocation contracts.
The [model](../../agda-oxide/jit/eval/admission.agda) assumes a priced
threshold and disjoint events. It shows that erasing bypassed work
leaves the decision invariant and a losing second window prevents
adoption. It does not establish prediction accuracy or prove the
implementation.

A prior recording can also veto the whole trial. Charge every
nonempty start, including a restart when transport becomes active.
Use the same workload, evaluation settings, guards and preceding
rules. A recording that stopped trying the rule is missing part of
the population. Keep the history external to the checker. Do not
retain terms, persist solver state or use a price as a proof.

[Projected_family.Trial](../../agda-oxide/jit/eval/projected_family.mli)
applies this policy during read-only checking. Release the profile
on rejection. Keep all guards and the original fallback on adoption.
This is a TrustedEval experiment under sections 14.7 and 22.4 of the
dependent JIT language specification v0.1. RuntimeJIT and the
production evaluator are unchanged.

The [measurements](../bench/history/2026_12_15_residual_admission/README.md)
show that a prior screen can suppress all 174 trial starts with
Glue and transport active. Without those hooks it admits the local
experiments. Always trying the rule still saved more allocation in
both settings. Prices are provisional, and measuring a full history
only to make one decision would be too expensive here. Can a small
periodic sample detect shifts in a long inspection while preserving
the cost of the already adopted path?
