# Project pattern variables in public abstract signatures

[agda-unimath's pullback cone for equivalences](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/pullback-cones.lagda.md#L248)
uses [an abstract proof](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/pullbacks.lagda.md#L144)
whose type contains a lambda over a nested pair. The checker represented
each name in that pattern by an auxiliary definition taking the bound
argument and projecting a field. On leaving the abstract block, it hid
those projections along with the proof. Outside the block two occurrences
of the same lambda could then disagree.

In [Binders.scoped_pattern](../../agda-oxide/semantics/elab/expressions/binders.ml),
register the local projections of a lambda or dependent function binder
as transparent. The record must still support eta. The argument comes
from the newest context slot. No user definition is checked while
registering these aliases. Restore the abstract block before checking
the body or codomain, including on exceptional exit. This changes which
new names receive seals, leaving the current permissions to unfold
existing definitions untouched.

[Regression tests](../../agda-oxide/semantics/elab/expressions/binders_test.ml)
check that the public type computes, the abstract term remains hidden,
different projections disagree and the local names cannot escape.
An opaque signature already checks with transparent binders. Keep its
existing treatment and the separate rules for pattern lets.

The [comparison](../bench/history/2026_12_14_binder_projections/README.md)
records the upstream checks, additional files and cost of checking
repeated abstract signatures. Other kinds of local definitions in
abstract signatures are outside this change.
