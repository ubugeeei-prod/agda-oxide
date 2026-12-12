# Pinned library checks at 87aaf90e

The [combined run](results.json) used a clean Darwin arm64 development
build at `87aaf90e04d604603be539688800371711eaa545`. Each module and
its imports ran in a fresh process with 30 seconds and 65,536 bytes per
stream. Other checks ran concurrently. The [previous run](../2026_12_12_package_coverage_8daf687e/README.md)
used ten workers. Compare outcomes across these runs and use the separate
paired measurements for performance.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 9 --output .tools/packages
```

| Package | Accepted | Gain since 8daf687e | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| [Standard library](compare_standard_library.json) | 1,113 / 1,187 | +4 | 74 | 0 |
| [Cubical](compare_cubical.json) | 126 / 1,091 | +2 | 965 | 0 |
| [agda2hs](compare_agda2hs.json) | 103 / 103 | 0 | 0 | 0 |
| Total | 1,342 / 2,381 | +6 | 1,039 | 0 |

All 1,336 earlier successes still pass. Three standard library checks
passed with warnings. The cumulative comparisons retain the baselines
from the project README. Use `./x corpus compare NAME BEFORE AFTER`
to inspect the path transitions. The [collector tests](../../../decisions/0855_corpus_summary_counts.md)
also check that each package contributes to the reported totals.

## Source checks against Agda 2.8.0

The [standard library importers](../2026_12_12_package_coverage_9cc34da5/upstream.md)
cover all 1,187 roots at the same pin. [Qualified imports](../../../decisions/0850_shared_file_aliases.md)
unblock Data.Fin.Induction. [Recursive tail descent](../../../decisions/0851_indexed_tail_descent.md)
and [nested record modules](../../../decisions/0856_nested_record_receivers.md)
together unblock Data.Fin.Substitution.Lemmas, List and Example.
The [environment traversal comparison](../2026_12_12_application_environment/README.md)
measures the cost of checking Data.Rational.Solver.

[Reciprocal level bounds](../../../decisions/0854_local_level_bounds.md)
unblock Cubes.Base and Cubes.Dependent. Agda accepted a module importing
[all 126 Cubical successes](cubical.json). Use the [Cubical procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with this run's rows and module name Accepted30. Its SHA-256 was
`281472206359b4991e81df0df708574f74f644f9ae320476bc3c299978e7dc9e`.

All 103 [agda2hs observations](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv)
still agree under ordinary checking. These results compare acceptance.
They do not establish equivalence of elaborated programs.

## Cubical after the upstream correction

The [upstream correction](https://github.com/agda/cubical/pull/1339)
changes the first corner of a square. Keep v0.9 pinned. For this
separate comparison, build agx in clean worktrees at `dd2d1c5d` and
`87aaf90e`. In separate copies of each checkout, set only the Cubical
gitlink and its manifest revision to
`f92da774dd687f717fd0db4e095768e1b73c7a8f` and its release label to
`f92da774`. Stage the two inputs for the gitlink check. This explains
`working_tree: true` in both reports. Use the corresponding unmodified
binaries with `./x corpus --fixture cubical`, seven jobs before and five
after. The two reports have the same manifest digest. This source tree
contains 1,257 roots, so its counts are separate from the table above.

| Compiler | Accepted | Rejected | Incomplete |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/before/results.json) | 111 | 1,146 | 0 |
| [87aaf90e](upstream/after/results.json) | 124 | 1,133 | 0 |

[All 13 gains](upstream/after/compare_cubical.json) retain the previous
111 successes. Agda 2.8.0 accepted all 124 imports using the same procedure
with module name Accepted and the corrected checkout. The importer SHA-256
was `2ed590e07b1f455ee4f565091b70e7a19e7453b9d71cee58884462d422416a4e`.
[Chain inference](../../../decisions/0857_chain_inference.md) and the level
fix allow Equiv.Properties to pass. Previously 887 roots first stopped
there at line 189. In the [new results](upstream/after/cubical.json), 484
reach Functions.Embedding:366 and 381 reach Structures.Pointed:38.

## Verification

The [follow-up CI run](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48982434877)
at `d5d504d1` checks all six new roots. Only the conformance test and
its corner diagnostic snapshot changed since the corpus build.
The arm64 report counts 4,472 named cases and 138 modules with tests
and safe specifications. The [instrumented run](coverage.json)
covered 114 implementations with zero skipped points.
