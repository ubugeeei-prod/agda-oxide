# Graded lists and function types

Four more [roots](additions.txt) at fbe73619 of Graded Type Theory are
confirmed, bringing the lower bound to 271 of 472. Agda 2.8.0 accepted
each root with --no-default-libraries and a library file containing that
checkout and standard library 2a5a0dec. With the checker from c481829c8
plus [1908](../../../decisions/1908_local_copatterns.md), run check --jobs 1
--diagnostics compact with the project and standard library src directories
as include roots. Reference, cached, native and projection produced identical
reports on each root. This measures newly checked paths, without attributing
these four results to the local copattern change.

| Module | Definitions |
| --- | ---: |
| Graded.Derived.List | 2,051 |
| Graded.Derived.Pi-Sigma | 336 |
| Graded.Derived.Pi | 335 |
| Graded.Heap.Usage.Properties | 1,560 |

The [previous 3,447](../2026_12_15_local_copatterns/README.md), these four,
[two Prelude roots](../2026_12_15_nested_delimiters/additions.txt) and
[TypeTopology's Pullback](../2026_12_15_type_topology_pullback/additions.txt)
form a disjoint union of 3,454 paths. All are present in the 9,424-path
manifest. Prelude reaches 89 of 139 and TypeTopology 431 of 1,035.
This is a cumulative lower bound.
