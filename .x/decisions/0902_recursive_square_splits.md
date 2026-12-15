# Split homogeneous squares with recursive field boundaries

Extend [direct recursive splits](0695_recursive_path_splits.md) to
the [homogeneous square constructor](0824_square_constructors.md).
Keep the full pair of path applications in the scrutinee refinement.
The evaluator exposes both interval arguments after the declared
fields. A closed square with computed edges and higher dimensions
remain unsupported for matching.

Restrict the scrutinee once per face, leaving the other interval
generic. Apply the owner to that edge and check the branch against
this expected value. The [face model](0895_square_split_faces.md)
explains why four corner checks are insufficient. For termination,
look through an applied path variable when that field and both its
endpoints occur in the same square pattern. Continue scanning all
arguments of the path application for recursive calls.

Agda 2.8.0 with double checking and all four agx evaluation modes
accept the copy operation and its interior computation in
[datatypes_test.ml](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml).
Both reject a mismatch at each of the four faces and a recursive call
on the original square. For the last two face mismatches agx reports
an unsolved constraint where Agda reports unequal terms.

At Cubical f92da774 take lines 1–90 of HITs/SetTruncation/Properties.agda
and rename the module to ObserveElim. Agda under the library flags and
agx in all four modes accept all seven definitions. The full file
moves from the recursor at line 36 to the constructor δ at line 105.
Its endpoints use an earlier path and a congruence. This is still a
rejection. [Measurements](../bench/history/2026_12_13_square_split_faces/README.md).
