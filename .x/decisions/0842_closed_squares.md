# Recognize earlier lines as sides of closed squares

The Klein bottle has one point and two loops. Its square uses one loop
in opposite directions along the two sides of the family. The other
loop supplies both endpoints. A homogeneous path between fields cannot
express this.

At depth zero in a constructor result, admit a square with fieldless
endpoints from the same datatype. Recognize both sides as a checked
earlier constructor applied to the fresh interval or its complement.
No arguments, projections or arbitrary interval expressions can hide
a recursive occurrence here. Open the second interval and require the
ordinary datatype target. Each corner has already been checked in the
constructor signature. The restriction to zero depth excludes parameters
and captured variables. Elimination still needs a separate check for
all four faces. The owned torus now reaches this check at line 24.

Pinned Agda 2.8.0 accepts Cubical.HITs.KleinBottle.Base as do the four
agx evaluators. A separate example computes all four sides. Both
checkers reject a reversed computation, a loop at the wrong point and
an eliminator missing the square clause. The example passes Agda's
additional double check. [Control measurements](../bench/history/2026_12_12_higher_paths/README.md#closed-squares)
compare existing path declarations.
