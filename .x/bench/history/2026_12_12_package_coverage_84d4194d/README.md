# Package coverage at 84d4194d

The [combined run](results.json) checked 1,356 of 2,381 modules successfully.
The clean Darwin arm64 development build at
`84d4194d78619463cd1318843ba181502cd36234` checked every source with its
imports in a fresh process. Keep the 30-second timeout and 65,536-byte
limit per stream. Other work ran concurrently. Use the linked controls
for performance comparisons.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 5a949b42 | Gain since 28c1a3f4 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,122 / 1,187 | [+2](compare_standard_library.json) | [+9](since_28c1a3f4_standard_library.json) | 65 | 0 |
| Cubical v0.9 | 131 / 1,091 | [+1](compare_cubical.json) | [+3](since_28c1a3f4_cubical.json) | 960 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | [0](since_28c1a3f4_agda2hs.json) | 0 | 0 |

All 1,353 successes from [5a949b42](../2026_12_12_package_coverage_5a949b42/README.md)
still pass, including three standard library modules with warnings.
[Resolving competing infix levels](../../../decisions/0867_infix_parse_choice.md)
unblocks Algebra.Properties.DistributiveLattice and BooleanAlgebra.
Cubical.Experiments.FunExtFromUA also passes.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda also accepted [all 131 Cubical imports](cubical.json). Follow the
[importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with these rows and the module name Accepted34. The importer SHA-256 was
`0fc19fbb80d18e50e2e5a7c72285421b5e2dee63456a756d58a2d503eda481f5`.
These checks compare source acceptance. Equivalence of elaborated programs
remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with five workers. The
isolated manifest and gitlink change explains `working_tree: true` in the
[report](upstream/results.json). The checker accepted 144 of these 1,257
modules, rejected 1,113 and left none incomplete. The checkout differs
from v0.9, so none of these counts contribute to the table above.

| Comparison on the same sources | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 33 | 0 |
| [28c1a3f4](upstream/compare_28c1a3f4.json) | 126 | 18 | 0 |
| [5a949b42](upstream/compare_after.json) | 131 | 13 | 0 |

[Record path assignment](../../../decisions/0868_record_path_assignment.md)
and [projected transport](../../../decisions/0869_projected_transport.md)
let Data.Sum.Properties and Foundations.Pointed.Homogeneous pass.
Agda accepted all 144 imports. The Accepted34 importer SHA-256 was
`62a6eb65297281890a50603f677f6f795ea306b303c63a9a1eec914c02a7c22b`.

In the [remaining rejections](upstream/cubical.json), 384 first reach
Data.Nat.Order:162, 302 reach Data.Bool.Properties:241 and 130 reach
Data.List.Properties:301. In a separate diagnostic copy of Nat.Order,
supplying the implicit k on the recursive calls at lines 162, 261, 355
and 360 lets both checkers accept the file. The original source remains
rejected and the copy is outside the measured corpus.

## Verification

The [checker CI report](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48986553921)
counts 4,494 named tests and 138 modules with tests and safe specifications.
The [instrumented run](coverage.json) reached 36,510 of 37,848 lines and
18,521 of 20,362 branch outcomes across 114 implementations with no
skipped points.
The [follow-up CI run](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48986805182)
checks 12 additional pinned source files, for a total of 4,506 named
tests. Only the fixture conformance suite changed after the corpus build.
