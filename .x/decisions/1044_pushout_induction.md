# Delay an ambiguous binder inside a path

In HITs.Pushout.KrausVonRaumer, the second argument of
`homotopySymInv (λ p i j → compPath-filler p refl (~ i) j) p`
determines that the first argument returns a path between paths.
Opening the outer path at i still leaves the family unknown.
Treating j as a function parameter at that point imposed a Pi type
and rejected the declaration. Writing the same tail as a separate
lambda let the later argument determine the type.

When opening a path leaves one ordinary unannotated explicit binder
and an unsolved target, check the tail through the existing postponed
lambda obligation. Preserve its scope and source tokens. Resolve it
using the later information or the normal final attempt to check a
lambda. Keep the outer boundary equations and check the inner path
endpoints when resolving the obligation. A function carrier must
also continue to work.

Do not synthesize a tail for typed, hidden, erased or pattern binders,
or when checking a continuation. Multiple remaining binders are
outside this change.

[Reduced examples and upstream modules](../bench/history/2026_12_13_pushout_induction/README.md)
exercise both endpoints and the choice of binder.
