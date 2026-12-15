# Infer a dependent partial family and check agreement

[Partial elements](0568_partial_elements_and_systems.md) use an
irrelevant face proof. In `PartialP φ A` the result at a proof `p`
is `A p`. Comparing the result only after supplying the irrelevant
argument can leave the family of `primPOr` open. Cubical Mini's
`Foundations/Prim/Extension.agda` exposes this at 20:27.

When both function types have the exact dependent partial closure
and convertible `IsOne` domains, try equating an inferred flexible
family with an expected bare local. Retain the full subtype check,
argument checks and metavariable obligations. A written family or a
different face still has to agree with the expected type.

Ordinary source applications of `primPOr` also need the agreement
check used for system clauses. For `primPOr i j u v`, restrict to
every consistent assignment for `i ∧ j` and compare the two sides
applied to the irrelevant proof. Require both sides even if one face
already reduces to an endpoint. A contradictory intersection imposes
no equation. A formula waiting for a metavariable follows the existing
Kan operation checks.

Two former reduction examples used different natural numbers on
overlapping faces. Agda 2.8.0 rejects both. Keep them as negative
tests and check the reductions with matching sides. A separate control
changes just one of the two subtype witnesses in Cubical Mini and
must fail on the intersection.

The [agreement proof](../../agda-oxide/semantics/elab/expressions/expression_systems.agda)
shows that equality on the intersection is necessary and sufficient
for the result to ignore the choice of side. The
[family proof](../../agda-oxide/semantics/elab/expressions/head_elimination.agda)
shows that changing the proof preserves the fiber and the value.
These statements model the side conditions. They leave the correctness
of the normalizer and unifier as separate questions.

[Replays and measurements](../bench/history/2026_12_16_partial_union/README.md)
include an upstream diagnostic difference. Agda's ordinary checker
accepts the original file. Its optional `--double-check` reports a
relevance mismatch for the inferred family.
