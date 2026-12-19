# 2787. Recover the sort of an inferred domain after instance search

In Cubical Mini's ordinal notation, a dependent pair binds a record W
through an instance providing the underlying type. Checking the relation
on W determines the domains of three hidden arguments. The type of
the projected domain can still be unavailable until the underlying
type instance reduces. Creating another universe level at this point
left an unsolved variable when leaving the pair's family.

For an inferred domain in cubical mode, if type lookup fails and there
are outstanding instances outside a trial, make one instance pass.
On progress retry the equations and the lookup. Keep the existing
sort obligation when the domain is still unknown.

The regression uses a relation applied twice to one element under the same notation.
Agda 2.8.0 accepts the bound element and rejects the record as an
element. The release build previously left the binder unsolved.
See the [package check and control](../bench/history/2026_12_19_cubical_mini_ordinals/README.md).
