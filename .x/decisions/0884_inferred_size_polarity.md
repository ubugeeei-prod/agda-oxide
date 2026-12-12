# Compute polarity after inferring a size parameter

In `Codata.Sized.Stream.Bisimilarity` line 74 and
`Codata.Sized.Colist.Bisimilarity` line 69, the recursive call under
`force` uses a proof at size `i` where one at `j : Size< i` is needed.
The constructor fixes the type of the unannotated parameter `i` to
`Size`. At `07bd2078` the polarity pass still saw the original
metavariable, so the size argument remained invariant. Writing the
size annotation explicitly made the reduced example check.

Follow Agda's [dependentPolarity](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Polarity.hs)
and instantiate solved metas in the datatype signature before computing
free occurrences. Read arguments and target from that telescope once,
then use both throughout the fixed point. Unresolved domains still
require equality. The comparison and constraint solver are unchanged.

Agda 2.8.0 with double checking and agx agree on two positive and five
negative examples. A delayed field allows restriction, a bounded size
field allows widening, and each reverse direction fails. A mixed use
rejects both directions. A later relevant parameter whose type depends
on the size prevents widening. As in [0527](0527_size_constraints.md),
these checks use sized types outside Agda's safe fragment.

The pinned standard library now checks `Stream.Bisimilarity` (51
definitions), `Stream.Properties` (45) and `Colist.Bisimilarity` (53).
`Colist.Properties` reaches line 124, where a generated with-function
has a different equality type. See [paired controls](../bench/history/2026_12_13_inferred_size_polarity/README.md).
