# Check both images of a wedge composition

HITs.Wedge.Properties at Cubical f92da774 exposed three distinct
conversion problems. The [replays and controls](../bench/history/2026_12_13_wedge/README.md)
cover all three.

At line 387, a split identifies different points in two compositions.
For a common rigid head splitting on the last argument of a nonindexed
higher inductive datatype, check that the motive ignores that argument.
Compare the parameters, source levels, carriers and extents. Then apply
the same map to both bases and walls and compare the resulting systems
on their common faces. Roll back a mismatch before ordinary spine
comparison. If the trial introduces constraints, retry the original
equation later. Keep the [restriction on arbitrary applied carriers](1038_composition_cost.md).

At line 656, follow Agda's doPiKanOp in
src/full/Agda/TypeChecking/Primitive/Cubical.hs. A checked pair of Set
levels witnesses fibrancy. Compose pointwise at the codomain level.
Top-level generalization can abstract a fresh level with no arguments
in the same scope as the function. Open levels with arguments remain
outside this extension.

At line 687, a delayed boundary equation calls a pattern lambda before
capture removal. Shortening its telescope later misaligns the original
arguments. If checking the lambda changes the pending equations, keep
the original capture list. A smaller example takes an unused argument
and contracts a line to its left endpoint. Replacing the constant side
with a loop through the interior must still fail. Can the guard track
just the pending equations which call this helper?
