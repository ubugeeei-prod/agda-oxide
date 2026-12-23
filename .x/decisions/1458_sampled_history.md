# Collect a residual prior during a check that is already needed

A [local trial](1448_residual_admission.md) can reject a candidate
early. Its counters then hide the suffix where the candidate might
have recovered. A separate unrestricted pass to measure that suffix
can cost more than the rule could save.

Use [Residual_sample](../../agda-oxide/jit/eval/residual_sample.mli) for
optional recording on one worker. Count starts and reached dispatches
exactly, even on cheap misses. Rotate one probe per power-of-two block
across inspection boundaries. Require two offset schedules to agree on
profitability. Charge the last incomplete pair at both extremes.
Keep nine integers, validate products before pricing, and return no
advice for insufficient data, disagreement or overflow.

[Projected_family.Sampled](../../agda-oxide/jit/eval/projected_family.mli)
trains the same shape in the first eligible openings. A single guarded
read can inform both the local trial and the prior. After a drop the
shape survives only until the end of the inspection or a restart.
Only a direct fusion earns credit. A nested entry invalidates an
enclosing probe. Discard history on failed or interrupted checks.
Use it only for scheduling comparable work with the same earlier hooks.
Never use an estimate as evidence for conversion.

This remains an opt-in TrustedEval experiment under sections 14.7 and
22.4 of the dependent JIT language specification v0.1. The Agda
[model](../../agda-oxide/jit/eval/admission.agda) proves that profitability
at a fixed cutoff is monotone between projections. It gives no accuracy
guarantee for the sample. The shared evaluator and RuntimeJIT are unchanged.

The [measurements](../bench/history/2026_12_15_sampled_history/README.md)
support stride 256 as a trial setting. The isolated accounting loop
retired 33.02% fewer instructions than its census. The Woset Simulation
prefix reproduced both census decisions at five offsets. Recording
during a local trial added 0.030% or 0.078% to median instructions.
Collecting while the rule was withheld cost more. Leave recording
off without a prospective consumer.

A periodic trace can still bias both schedules. Can we detect changing
traffic and stop probing stable sites without hiding a late recovery?
Can several rules share one dispatch counter while preserving their
different residual populations?
