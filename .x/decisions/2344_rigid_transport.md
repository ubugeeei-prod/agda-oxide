# Move a point field whose type is stuck on a rigid index

In Cubical.ZCohomology.Properties at 394:13 the point of HubAndSpoke
carries a sphere at a successor index. The sphere family cannot choose
between one and two successors until its index is known. The evaluator
therefore left transport around the whole point.

Distinguish a rigid blocker from a live metavariable in the
[unary constructor rule](1009_unary_transport.md). When the constructor
has a single relevant, unerased field, its parameter telescope already
determines the field's level. The transported point contains a transport
of the field at that level and the original face. Keep the blocker for
a live metavariable and for multiple fields.

Agda 2.8.0 accepts the fixed and variable face examples. Dropping the
inner transport or changing the field fails. See the [four-mode
comparison](../bench/history/2026_12_17_rigid_transport/README.md).
The original root next fails at a distinct path boundary at 553:1.
