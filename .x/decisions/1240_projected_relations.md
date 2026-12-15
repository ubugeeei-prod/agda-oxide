# Compare projected relations before opening the lambdas

The [constant path work](1234_constant_paths.md) left many repeated
comparisons in Woset. Two costs have different remedies. Both belong
to ordinary conversion in every evaluation mode. Neither depends on
runtime code construction or a target instruction set. The owner's
*Dependent JIT Language Specification v0.1*, sections 9.4, 14.7 and 22,
motivates keeping this local reasoning separate from scheduling,
persistent reuse and evaluator specialization.

## Discharge equal endpoints

After forcing, the only nullary definitions recognized as interval
expressions are the two endpoints. Copies of the same endpoint have
identical normal forms and cannot block. Keep the initial step and
depth check. Skip the two normalizations only for the identical global
with two empty spines. Different heads, blocked terms and applied
operations keep the existing De Morgan comparison.

## Inspect a projected binary relation

In `less a = Σ[ a′ ∈ ⟨ A ⟩ ] a′ ≺ᵣ a`, readback and a local definition
present the same relation in two ways. One closure projects twice from
a variable. The other calls a lifted helper which gets the structure
and projects its relation. Both apply the result to the fresh variable
and then to the captured upper bound. Repeated occurrences can have
different code, environment lengths and unused values.

Use this rule only during an [inspection](1057_lambda_inspection.md)
with unique call inference and the stable opening guard. At least one
side must expose two direct projections. Require the same field indices
and projection identifiers. Read the two captures on each side at
their own positions. The receivers must be bare rigid variables with
the same level, as must the trailing arguments. Projection and
application on a rigid variable merely extend its spine. The ordinary
lambda comparison supplies the same fresh argument to both sides.
Consequently neither side can require solving. Preserve every earlier
request to replay. A standalone read and a solving replay still open
the lambdas.

For an alias, require its complete argument list to forward consecutive
captures, ending at slot one under the lambda. Plain binders restore
those captures in order. Slot `r` in the clause therefore denotes slot
`r + 1` under the lambda. Require the current visible, builtin-free
trees of both the alias and the getter at their exact arities. The
getter returns a field waiting for the receiver. Validate both
[field plans](1024_resumed_fields.md) against their current trees.
Only the receiver can affect the selected field, so there is no need
to evaluate the discarded parameter expressions for this equality.
Ordinary evaluation is unchanged.

Bound each call and each capture lookup to 32 entries, with at most
two helpers and two field plans. A miss resumes the existing lambda
comparison. No table or conversion result is retained. In particular
a metavariable is never forced to establish either rigid capture.

## Evidence and limits

[ProjectedRelation.agrees](../../agda-oxide/semantics/core/eval/eval.agda)
models collecting the forwarded variables, binding them and selecting
both fields with the ordered surplus arguments. It assumes the field
operations and evaluated parameters. It does not verify the OCaml
recognizer. [Executable tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
cover both orientations, all four modes, changed fields and captures,
unresolved arguments, stale plans, operand capture, the lookup limit,
step exhaustion and replay.

The [measurements](../bench/history/2026_12_14_projected_relations/README.md)
also include a rejected attempt at remembering completed calls. Matching
the argument graphs raised work at the first guard by 16.1%. The
selected rules reduce steps by 18.4% and cumulative allocation by 21.4%
through the later assignment, with essentially unchanged live data.
Which remaining structures survive that retry, and which of their
references are needed by pending equations?
