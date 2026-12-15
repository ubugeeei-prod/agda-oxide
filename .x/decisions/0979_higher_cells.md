# Match higher cells with independent field boundaries

Cubical.HITs.2GroupoidTruncation uses a four-dimensional constructor.
The datatype checker could open its type but splitting, evaluation
and structural recursion each stopped at a cube.

Keep the line and square rules, including computed square edges.
For a higher cell, open the path family at one fresh coordinate at
a time. Require every boundary to be a field of the same split.
Retain the direct split restriction. Check both endpoints of each
coordinate while the others are generic. Charge the extra traversal
to the checking budget.

The evaluator walks path applications from the outside towards the
constructor. Collect the coordinates in source order for boundary
checks and bind them newest first for the branch. The [coordinate
model](../../agda-oxide/semantics/core/eval/eval.agda) proves that these
operations recover the original order and preserve field lookups.
It assumes the path spine and does not prove its recognition.

For a cell with n coordinates, a field may supply a face with at most
n − 1 coordinates. Count eliminations already applied to the field
before accepting another one. As for [inferred faces](0978_inferred_cube_faces.md),
require the field and both possible endpoints to come from the same
constructor. Indexed families and general dependent boundaries remain
outside this rule.

Agda 2.8.0 and all four agx modes checked the two groupoid truncations
and their Properties modules. Agda double-checked the [four-dimensional
copy operation](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml) and
the interior computation. Both checkers rejected all eight single-face
changes and recursion on the whole cell. Masking a coordinate change
on preceding boundaries makes the selected check observable. Both
also accepted a five-dimensional copy. The targeted native suites ran
191 cases. [Paired measurements](../bench/history/2026_12_13_higher_cells/README.md)
use the three-dimensional case on both builds.
