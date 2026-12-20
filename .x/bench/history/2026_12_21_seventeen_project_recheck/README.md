# Recheck the seventeen complete projects

Replayed all 2,483 checked paths in the [previous replay](../2026_12_21_seventeen_projects/README.md).
All 341 reference invocations succeeded. Each [ordered output digest](verified.tsv)
matches the previous SHA-256 of the checked lines, including the original
path and definition count. The fixture revisions, path order and options
are unchanged. This is a cross-revision regression check. It adds no
paths or projects to the cumulative inventory.

The release at `60e11f416` checked 15 projects. Its SHA-256 was
`24c9996c083e2680378be66b90b61efa852e132b956b93aa99f3e0034a949ebd`.
The standard library ran in batches of 1,024 and 163 paths. Each of
the 98 standard_library_classes paths ran separately.

The release at `0426f3048` checked all 227 mech_type_theories paths
individually and all 546 Cubical Mini paths in one invocation. Its
SHA-256 was
`00f7be776794943117033a8505988a28dbf713dd2fb3eb363d3883250d037618`.
The 39 generated Cubical Mini dependencies are outside the inventory
and contribute no checked paths.

Times are sums across invocations per project. Maximum resident size
is the largest individual process peak. These runs shared the machine
with other checks.
