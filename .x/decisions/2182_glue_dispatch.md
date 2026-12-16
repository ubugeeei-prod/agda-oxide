# Share the path argument at a Glue miss

The [segment experiment](2163_glue_segments.md) tested a candidate
whenever any family was opened. Its projection consumer occurs at
the zero-extent transport entry. In the [new census](../bench/history/2026_12_16_glue_dispatch/README.md)
all 78,550 nested candidates at 600M in the original workload
instead had identity consumers. They earned no credit.

Expose the existing direct-slot test through `Glue.dispatch`. Return
an unboxed pair with the completed transport and an optional path.
An earlier hit ends the operation, and a direct path never supplies a
hint. Only a computed miss can pass its actual subterm to
`Glue_opening.projected_candidate`. Read no environment cells while
routing. Recheck every dynamic guard before using the specialization.
An unselected opening runs normally. The driver keeps no hint across
calls, and there is no extra index or change to the general record
cache. This limits work for other workloads as well.

On the corrected 600M Simulation prefix, 32,759 fixed shape tests
replace 1,783,576 family tests. All 15,471 fusions remain. The
[residual price](1448_residual_admission.md) admits the trial at
+74,000. Process-level instruction measurements show no reliable gain.
Keep the routing API available to EvalJIT drivers. Keep the reduction
itself in a disposable TrustedEval driver under sections 14.5–14.7 and
22.4 of the dependent JIT language specification v0.1. RuntimeJIT and
the installed evaluator have no hook for this trial.

[Repeated endpoint joins](2171_repeated_endpoint_joins.md) added a
tick to each visited join. The existing EvalJIT plan only accepts a
literal join of the fresh coordinate and its complement. Pay exactly
one tick after the opening charge and before the transport frame,
including at low fuel. The unmodified `e3161744` failed both endpoint
and centre differential suites. Adding just that tick passed all
15 existing cases. Use the corrected checker for integration controls.

Can the current path producer pass a guarded result directly to the
next field consumer while preserving both field evaluations and their
resource exits? The dispatch saving alone does not justify enabling
the full rule.
