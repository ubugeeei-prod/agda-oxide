# 2831. Infer path endpoints before splitting nested clauses

In SphereProduct at 348 the path proof under congruence is built by
function extensionality and uncurrying a pattern lambda. Checking it
before comparing the result leaves the motive open. In a small example,
writing the two hidden endpoints explicitly made the same split work.

For a named map followed by a proof containing clauses, check the map
in place when the goal is a path. If the remaining binder gives a path
whose two endpoints apply that map independently of the proof, compare
each image with its expected endpoint. The family can still depend on
the proof. Keep checking the argument and the complete result. Move
the operand selection alongside the record and path witness checks.

The example detects replacing the meridian parameter with the other
argument. Keep the original split restrictions. The upstream proof
now reaches a comparison between calls to the same local helper at
350 with different outer captures. See the
[control](../bench/history/2026_12_20_cubical_mapped_endpoints/README.md).
