# Stop private component walks at the first dependent level

## Decision

[The Woset handler measurements](2381_woset_handlers.md) found
repeated free-level walks during lambda comparison. When closing a
line at `size`, a live rigid variable at level `size` or higher already
rules out capturing this component unchanged. Continue with the
existing reconstruction or ordinary readback. A positive answer still
requires completing the traversal with the transport liveness rules.
Callers asking for an exact maximum retain that operation.

Use this test inside a record-line scope when a solve has disabled
its shared bound table and the capture warmup has ended. This avoids
discarding work that could populate a current table. Leave the
original walk in place during operand capture and rewriting. A single
query type keeps the two ordinary maximum requests constant and
passes the ceiling only for the private test. No new table or
persistent reference to a value is needed.

Charge the witness and enter its depth as usual. On the local early
exit restore the caller's depth and keep the fuel and peak depth
already charged. Never publish a partial maximum. Propagate resource
errors. A failed capture decides neither conversion nor unification.
The current scope and value determine the answer on the first visit.
This belongs in shared evaluation under the owner's *Dependent JIT
Language Specification v0.1*, sections 9.4, 14.7 and 22.4. It changes
neither EvalJIT admission nor RuntimeJIT.

## Evidence

[The specification](../../agda-oxide/semantics/core/eval/eval_limits.agda)
proves `TransportScope.fits-agrees` for the same sequence of live and
ignored contributions. The proof leaves the implementation of the
walk and the choice of live slots to executable tests. Tests in all
four evaluator modes exercise rollback, an exact query after a short
walk, unused slots, reconstruction and the warmup boundary. A wide
constructor falls from 303 charged visits to two. Separate tests
exhaust step and depth budgets before the witness.

[Measurements and replay patches](../bench/history/2026_12_17_component_bounds/README.md)
show 68.95% fewer component steps and 5.83% fewer process instructions
at a matched checkpoint. Completed controls spent 0.06% to 0.26%
more instructions. Applying the test before warmup raised median peak
RSS on the polynomial control by 7.25% with the same query type.
Reusing the capture threshold limited that increase to 0.12%.
Simulation still exhausts its budget. More large quotations fit in
the remaining steps and process peak RSS at that limit rose 39.48%.

## Follow-up

[A previous construction trial](2160_bound_queues.md) charged every
eligible lambda. Moving the existing recent-capture lookup ahead of
the walk could save only 4,932 steps on the observed matches. Leave
the capture representation unchanged. Can the face substitution in
`unify_glue` avoid quoting the same projected field at successive
binder depths? Measure the identities and dependencies before
retaining values or specializing any repeated sequence.
