# Keep record arguments of projected indices during abstraction

In Mint.Soundness.Nat the result type of `recurse` opens a local record
module. Its field and the two indices inferred from that field refer to
`gT′ (cons-N ...)`. Normalizing all three occurrences exposed a proof
about `drop (ρ ↦ a)` inside the definition of `cons-N`. A later rewrite
then changed the proof without changing the family parameter that fixes
its type. The kernel correctly rejected the resulting helper.

Keep the call to a nonempty eta record builder when it supplies the
last argument of a projected application. Preserve it when renaming an
inferred index, specializing a local projection, reading back the captured
reference, replacing solved metas and refining the split telescope.
If the call arguments escape the available scope, fall back to the
reduced value. The ordinary occurs, scope and generated type checks
still apply. Unique mode does not infer arguments by inverting calls.

Constructor and lambda scrutinees still require fully reduced domains.
Later scrutinees also need the normal forms of earlier ones. Keeping
calls indiscriminately broke Data.Nat.GCD, Agda.Core.Rules.Unification,
Miller's MetaRens and MLTT.Soundness.Pi. Normalizing too early also
breaks the recursive split. The narrower version passes all four and
NonCumulative.Ascribed.Soundness.Realizability.

Agda 2.8.0 and the [paired examples](../../agda-oxide/semantics/elab/clauses/abstraction_terms_test.ml)
accept the builder and reject a record literal with the same fields.
For an index without a projection, the checker can still expand a builder
too early. How to retain those calls without obscuring genuine occurrences
in the rewrite target remains open.
See the [release comparison](../bench/history/2026_12_19_projected_record_indices/README.md).
