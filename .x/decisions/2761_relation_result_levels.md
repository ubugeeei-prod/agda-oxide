# 2761. Result levels of binary relations

A generalized relation can occur beside a projection whose carrier
must already be known to check a function application. Extend the
[family recognition](2587_family_result_levels.md) to at most two
explicit binders. Use distinct rigid arguments and retain the check
that all other non-level dependencies have been solved. Keep the
instance obligation for comparison after generalization.

Agda 2.8.0 and the release checker accept the application after R x x
fixes the domain and reject identifying an independent domain of R
through R (f x) (f x). The updated
[specification](../../agda-oxide/semantics/elab/constraints/instances_levels.agda) proves the selection
property for recognized identities, including relations with two
input levels. It does not prove the recognition procedure.
Data.Quotient.Set.Properties now reaches the proof macro in a
section on line 40. See the
[control](../bench/history/2026_12_19_relation_result_levels/README.md).
