# Demand only the inputs of a transport reduction

[Woset](../bench/history/2026_12_14_path_line_demand/README.md) spends
millions of steps finding a fresh point for path applications. It also
reads back a large partial type to supply the parameters of a projection
during [Glue transport](0678_glue_transport.md). Both demands follow from
the checked terms. Keep these rules in the [common evaluator](1021_common_evaluation.md).
They need no runtime samples, new cache entries or target-specific code.

## Open the captured line

At a fresh rigid point, `λ i → pathApply ℓ A x y p i` opens to the body
of `p` if that capture is already a lambda. Require exactly six arguments
of the registered, visible path eliminator and the new variable in the
last slot. Look up a direct capture in the first 32 environment cells.
Compute freshness from this lambda alone, or apply the existing
[record guard](1200_suspended_record_families.md) to it.

This is local to opening a family in transport. Keep the original arguments
for a stuck result, including a face blocker. Endpoint reduction, projecting
a stuck transport and conversion can still observe the wrapper. Do not force
a meta to meet the guard. Operand capture and rewriting retain the full call.

## Project the forward map

The embedded equivalence function takes four parameters and an equivalence.
Recognise five plain binders followed by a body applying a projection to
slot zero. Validate the projection with the [existing field plan](1024_resumed_fields.md).
It checks at most 31 parameter applications, the exact arity, visibility and
identity of the current case tree. Both functions must be visible and free
of builtins. Require unique call inference, no operand capture and no active
rewrite rules.

The field body reads only the record. In this case the Kan operation can
obtain the equivalence at zero, project its map and apply it to the element.
Skip constructing the partial type line, its level and the source arguments
used only by the projection. The ordinary resumed call outside this rule
still evaluates its parameter terms. Charge the two body entries and
release the projection's depth before applying its result. Transport along
the base and selection of the centre at one stay unchanged.

[PathEndpoints.open-captured and FieldCall.image](../../agda-oxide/semantics/core/eval/eval.agda)
establish the substitution and argument selection equations in their models.
[Evaluator tests](../../agda-oxide/semantics/core/eval/eval_test.ml) exercise the
actual guards, endpoints, resource limit and fallback paths. The proofs
do not establish a refinement of the OCaml evaluator.

The later Woset retry needs 14.6% fewer steps and 13.0% less cumulative
allocation. Explicitly picking branches of the partial union costs more
than the projection rule alone. The whole input still exceeds 650 million
steps. At the first guard 79,245 equivalence closures share their
syntax, but adjacent captures have different identities. Can the
evaluator share the traversal while substituting each fresh environment
and preserving blockers?
