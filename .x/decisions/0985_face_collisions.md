# Retain colliding reads during a sibling face comparison

The [first read in fillCube4](0981_cubical_expansion.md) sees many values
with equal structural prefixes. Keep the primary table and the ordinary
eight probes. During shared face readback only, put rejected insertions
in 64 rotating buckets of eight entries. Reuse the existing hash and
allocate the arrays on the first collision that exhausts all probes.
Look there after a primary miss. A hit requires the same object and
binder level. Keep the existing primary capacity limit and publish
only completed terms. Both tables disappear after the first read.
The [sibling plan](0960_face_operands.md) still checks the solution
state and applies both proofs under each map.

Replacing the entire table also sped up this input, but could displace
long-lived shared values. Restricting a constant closure by its captured
path point rarely helped because other dimensions still demanded the
full read. Keep neither shortcut. Whether deeper restriction can avoid
constructing the family of a neutral path remains open.

[Measurements](../bench/history/2026_12_13_cubical_sharing/README.md#sibling-faces)
include rejected variants, proof applications and comparisons.
The completed-read and sibling stability models still apply under their
existing assumptions. [Tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise collisions, levels, identity, eviction and primary retention.
