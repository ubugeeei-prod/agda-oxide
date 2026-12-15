# Follow a path field through ordinary arguments

In the universal property of sheafification, the separation proof
takes one patch before the interval. The compatibility proof takes
six arguments. Both endpoints are built with the same restriction
constructor. Treating the whole interval application as opaque lost
the constructor field in recursive calls under congruence.

Keep the rigid head and its application spine when the original
variable is unrefined and the syntactic applications match every
ordinary elimination. Charge each step. Require matching constructor
heads at the endpoints and exactly their declared field counts to
exclude extra coordinates of a split. The interval supplies no
decrease. As in [nullification](1045_nullification.md), the enclosing
pattern must supply the decrease. The existing call traversal still
visits the endpoint terms and all arguments.

Agda 2.8.0 and Ag2O accept the [reduced recursive function](../../agda-oxide/semantics/elab/datatypes/termination_test.ml)
on a field applied to two Booleans, including a decreasing call in
the first argument. Both reject a call on the whole input, directly
and inside that argument. General endpoint expressions remain open.

See the [upstream checks and paired control](../bench/history/2026_12_14_path_fields/README.md).
