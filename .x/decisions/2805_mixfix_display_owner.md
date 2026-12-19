# 2805. Check a display through its mixfix owner

Cubical Mini displays `Poset[_,_].po a b` as `Poset[ a , b ]`.
The existing check for named where helpers expected a plain module
name on the left and three tokens on the right.

For the five-token form resolve the expression through the existing
notation table and require the operator's name to equal the helper's
owner. Keep the checks on the qualified source, both distinct variables
in order, the defined target and the display graph. Keep other forms
undecided under warning errors.

Agda 2.8.0 and the release checker accept a reduced named where helper.
Agda reports an unused display variable for a repeated argument and a
scope error for a missing name. The checker conservatively refuses both
under warning errors. Exact diagnostic parity remains open.

[Package and timing evidence](../bench/history/2026_12_19_cubical_mini_pointwise/README.md)
