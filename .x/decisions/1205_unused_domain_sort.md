# Infer large domains in signatures that discard the function sort

The first hidden family in equality's `J₀⇒Equivalence-relation⁺` has
type `(l : Level) → Reflexive-relation l`. Its sort is `Setω`. The type
of the first token parameter in agdarsec's `param` also lives in
`Setω`, but the record expression in the body supplies that information
later. Giving every omitted domain a finite universe rejected both.

Record whether the enclosing Pi sort is unused when creating the
ordinary omitted-domain obligation. Signature checking restores this
mode before settling obligations, so consulting the mode at settlement
would lose the distinction. Do not transfer it to adopted field holes.
The separate Level-universe and Cubical binder paths stay unchanged.

Check the inferred type of the domain solution. If it is a Setω sort
and the signature discards the Pi sort, the private finite level has
no role in the resulting type. Close only that unsolved placeholder
with zero. The domain solution stays intact. Ordinary conversion still
checks explicit domains, constrained levels, ordinary argument holes
and products whose sorts are needed, including record fields. An
undetermined domain remains an obligation.

The local Agda specification proves the two computation laws by
reflexivity. Native controls also reject a smaller universe, a small
record field, a wrongly annotated domain, a missing family application
and an unconstrained binder. The [measurements](../bench/history/2026_12_14_unused_domain_sort/README.md)
include a pair of explicitly typed parameters to compare equal outputs.
The separate disagreement in equality's `cong-canonical` remains open.
