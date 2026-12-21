# Inherit the endpoints of a projected relation

A generalized proof can inherit its type from a binary relation
projected through two records. The implicit endpoints are inserted
inside the signature, under local binders. Neither endpoint may refer
to those locals when the proof itself lives outside their scope.

For a rigid outer receiver, check the projected field and both
endpoint binders before narrowing. Require a defined, unsealed record,
a relevant field, two relevant non-erased endpoints and a universe
result. Only narrow fresh unfrozen holes applied to the entire local
context. Do not prune the receiver, rewrite through definitions or
discard the equation. Retry it before inheriting open dependencies.

Agda 2.8 accepts the reduced example and rejects fixing a generalized
endpoint to true. The previous checker reported a distinct carrier
`eq.A` in the valid example. The changed checker infers both endpoints,
rejects the fixed one and still reports a hole in the proof.
Equality's `Erased/Level-1` advances from 1429:5 to the implicit
argument at 1908:17. It remains outside the coverage count.

See the [control measurements](../bench/history/2026_12_21_projected_relation_endpoints/README.md).
