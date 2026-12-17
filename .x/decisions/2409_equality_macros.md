# Supply equality endpoints before running proof macros

A tactic that inspects its normalised goal needs both endpoints.
Tactic.Nat.Simpl.Lemmas first needed instance projections in its
goal resolved. Later uses of the same tactic depended on indices
left as underscores and an endpoint shared with a following proof.

Apply the existing pre-macro settlement for paths to built-in
equality as well. Keep the exclusions for trials, captured operands
and active rewriting. When a cancellation function takes explicit
indices written as holes before a proof, continue planning through
those indices so its result can constrain them. Leave erased and
irrelevant arguments to the ordinary insertion rules. Delay a proof
macro while checking an adjacent equality proof, retaining the
original application order.

A reduced example covers an instance field, cancellation at two
inferred indices and a proof in the first argument of a composition.
Agda 2.8.0 and Ag2O accept all three. The executable suite also rejects
a false endpoint. The reflector still withholds terms containing
unresolved metavariables. See the [ByEq comparison](../bench/history/2026_12_17_equality_macros/README.md).
