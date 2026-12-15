# Check computed square faces and recursive cubes

Cubical f92da774 uses [a square with computed edges](0909_computed_square_edges.md)
and a recursive cube in the same eliminator. On a direct split a face
can reduce to a point or to an earlier path at a generic coordinate.
Run its checked branch with the restricted scrutinee and the earlier
constructor fields. Keep the owner neutral on variable fields.
Cubes require six fresh field boundaries. Restrict each coordinate
separately, preserving the other two, and dispatch the interior branch
with all three interval arguments after the ordinary fields.

When comparing recursive arguments, account for a second application
of a path field on a cube. The field and the possible endpoints must
belong to the same real split at each step. The applied shape retains
its spine. Ordinary traversal still checks calls in the arguments.

Inlining nested congruences can discard a family containing calls on
the endpoints. In the unguarded Cubical call scan, visit discarded
arguments under their missing binders before substituting the supplied
path. Keeping the partial application intact compared a call on a new
variable rather than on the actual square field. Guarded groups and
arity analysis retain their conservative treatment.

Agda 2.8.0 with double checking and agx compute the interior of both
[copy operations](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml).
Both reject interchanging the computed square edges and all six cube
face mutations. Agda accepts the unused recursive argument of an inline
constant function. agx still rejects that call, conservatively retaining
the termination obligation.

Rename lines 1–137 of HITs/SetTruncation/Properties.agda to ObserveGpd.
Both Agda under the library flags and the four agx evaluators accept
all 14 definitions. The full file moves from line 118 to a mismatch
at line 146 in a path family. [Control measurements](../bench/history/2026_12_13_computed_square_edges/README.md#elimination).
