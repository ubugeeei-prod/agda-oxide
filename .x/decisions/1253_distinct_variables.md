# 1253. Preserve distinct written variables during generalization

## Failure

Consider `variable A : Set`, `x y : A` and polymorphic identity `id`.
The signature `id {B = x ≡ x} ≡ id {B = y ≡ y}` forces two written
variables to be equal. Agda 2.8.0 rejects the signature with a projection
mismatch. The processor assigned one variable to the other, generalized
only one argument, and accepted a proof by reflexivity. The monomorphic
wrong endpoint in [1252](1252_endpoint_levels.md) has this shape.

## Decision

Check representative identities after the postponed equations have
settled and before ordering the generalized telescope. The signature
records one instance per written variable index. Dependencies introduced
inside its type have separate scopes. A written variable may therefore
be solved to a dependency, but two distinct written indices must not
become a single generalized argument.

Examine assignments of written variables only. Reject a collision when
both representatives are the same flexible head applied to the complete
outer context in order. This check compares identities of generalized
arguments. It does not compare the types of independent variables or
perform conversion on their values. A second spelling of the same
variable retains its original index. Proof irrelevance and irrelevant
arguments can also make two applications convertible without merging the
arguments.

The scan costs one pass over the written variables and one further pass
per assignment to such a representative. The worst case is quadratic
in the number of written variables. Each visit charges the existing
step budget. The check retains no additional index or cache.

## Evidence and scope

The adjacent Agda specification exercises aliases and a shared
dependency. Agda 2.8.0 accepted it with `--double-check`. The isolated
native run passed 35 named cases and the differential test covering
1,500 generated declarations. The [paired checks](../bench/history/2026_12_14_distinct_variables/README.md)
preserved all nine Agda-accepted probes in four evaluation modes and
corrected nine false acceptances.

This check covers direct collisions of full-context representatives.
It does not address all specialization of a written variable to a
structured term. Generalizing a single variable of eta-expandable
unit type remains a separate discrepancy with Agda.
