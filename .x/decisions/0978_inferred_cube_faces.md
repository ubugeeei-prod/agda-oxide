# Retain split evidence for inferred cube faces

Cubical.HITs.GroupoidTruncation.Properties used four inferred faces
in each of `rec` and `elim`. Writing the two point calls and two path
lambdas explicitly made both definitions pass. Reopening a solved
argument quotes the solution after substitution. The identity
environment used to inspect its calls has lost the constructor split
that justified [descent through the path field](0910_recursive_cube_splits.md).

Use the active leaf as a second source of split evidence. The quoted
variables retain their levels under new binders. Keep evaluating in
the identity environment to avoid a second substitution. The path and
its two endpoints must all be fields of the same constructor. Clear
the leaf before visiting any sibling.

Agda 2.8.0 and all four agx modes accepted GroupoidTruncation and its
12-definition Properties module. Agda also double-checked a reduced
copy operation. Both checkers rejected a wrong first face and an
extra recursive call on the whole cube. The [tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
keep those controls together with the inferred faces.

[Paired measurements](../bench/history/2026_12_13_inferred_cube_faces/README.md)
use the explicit version for equal work.
