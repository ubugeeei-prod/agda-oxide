# Keep branch fields out of a recursive path call

A direct path split can follow a point split on a different argument.
Require the newest context slot to be the newest exposed argument.
A constructor field alone is insufficient. Keep the existing restrictions
on open faces, higher dimensions and erasure.

For the neutral owner call, select the exposed arguments from the
refined branch environment and prepend the free prefix. A point branch
still runs with its full environment. See the [slot model](0886_nested_owner_arguments.md).
Tests check both endpoints separately, a missing inner branch, an outer
module parameter and a hidden parameter.

Agda 2.8.0 and agx accept the binary truncation recursor from Cubical
f92da774. Repeating the left recursive call on the right fails at i1
in both. The first diagnostic in the full Properties module moves from
line 38 to line 256. [Control measurements](../bench/history/2026_12_13_nested_path_splits/README.md).
