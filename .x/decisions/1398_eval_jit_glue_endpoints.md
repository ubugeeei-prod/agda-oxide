# Return the live transport through a checked Glue fibre

[Selective inputs](1396_eval_jit_glue_inputs.md) skipped the construction
of the line. Each of 164,791 Woset hits still evaluated both endpoints.
The [survey and controlled comparisons](../bench/history/2026_12_15_eval_jit_endpoints/README.md)
showed that the right proof took ten of the remaining sixteen ticks and
returned the very value it had received. The value itself varied. An
identity check on sampled results cannot justify returning a new input.

## Derive a continuation for the observed opening

Keep the rule in EvalJIT under the TrustedEval boundary from
`dependent-jit-language-spec-v0.1.md` §§14.5–14.7 and 22. Use only the
active checked environment, selectors, solved metas and operands of a
completed opening. The kernel, RuntimeJIT and code emitter are unchanged.

[Glue_centre](../../agda-oxide/jit/eval/glue_centre.ml) follows the
checked right branch with opaque captures. Supply a distinguished
symbolic value when applying the fibre proof. Recognize a result only
when the two centre projections select that input. Taking a field of
the input, calling it, or reaching an unknown split prevents admission.
The analysis visits discarded arguments too, because strict evaluation
can fail or spend ticks before returning the desired field.

Only follow bounded applications, pairs, identity lambdas, closed solved
meta prefixes, ordinary binders and the direct two-argument copattern
projection. Reject demand discovery, active demand, special field calls,
sharing-sensitive binary evaluation and unsupported reductions. A single
budget of 256 visits covers the expansion, with eight arguments per
call. Count the ordinary selection, body and projection ticks. Counting
all entries gives a conservative bound on nested depth. Discard the
symbolic values after installation and retain the two counters under
the opening guards.

## Use the strongest applicable reduction

On the smash-product roots the right endpoint alone qualifies. Use the
ordinary forward map and transport, then check the remaining budget.
A low budget runs the right endpoint at its original position.

On Woset the left endpoint pairs two variables, and the selected
equivalence is itself a two-field constructor. The projection identifies
a live operand already guarded by the opening. A constant type line at
the observed applied record follows the evaluator's
`applied_record_family` rule. It leaves a neutral transport without
consulting the record cache. Retain the forward, type and level operands.
Charge the left selection and two projection steps only with adequate
fuel and depth. Apply the live map to the current base in its original
depth frame. Spend the transport tick and build both constant closures
and the neutral spine anew. If the map used more fuel than expected,
resume at the right endpoint. Never retry a failed application.

## Evidence and limits

The [Agda specification](../../agda-oxide/jit/eval/glue_centre.agda)
proves the projection and charging step given a symbolic shape relation.
It assumes an effect-free prefix and sufficient depth. Establishing
that the OCaml recognizer derives the relation remains open.
[Tests](../../agda-oxide/jit/eval/glue_centre_test.ml) exercise both
paths, state changes, resource exits, analysis limits and fresh result
ownership. Differential execution agreed on 167,699 hits across three
roots. Whole-process instructions fell 1.23% on the Woset Simulation
prefix. Other roots showed no consistent reduction. Keep observation
private and the ordinary continuation available.

The remaining map consumed two ticks per Woset hit. Its output escapes
through the neutral spine. A follow-up should measure the later consumers
of that spine before trying to eliminate its construction.
