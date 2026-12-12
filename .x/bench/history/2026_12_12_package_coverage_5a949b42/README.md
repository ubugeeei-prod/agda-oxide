# Package coverage at 5a949b42

The [combined run](results.json) used the clean Darwin arm64 development
build at `5a949b4244b05a8ffbee5a3938d1415bff6d17af`. Each check starts a
fresh process with the pinned source and its imports. Keep the default
30-second deadline and 65,536-byte stream limits. Compare verdicts with
[28c1a3f4](../2026_12_12_package_coverage_28c1a3f4/README.md). Other
work ran concurrently. See the individual decisions for paired timings.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 7 --output .tools/packages
```

| Package | Accepted | Gain | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| [Standard library v2.4](compare_standard_library.json) | 1,120 / 1,187 | +7 | 67 | 0 |
| [Cubical v0.9](compare_cubical.json) | 130 / 1,091 | +2 | 961 | 0 |
| [agda2hs v1.4](compare_agda2hs.json) | 103 / 103 | 0 | 0 | 0 |

All 1,344 previous successes still pass. The new total is 1,353 of
2,381, including three standard library modules with warnings.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The standard library gains include Algebra.Module, its biased structures,
Lattice, InfiniteDescent and three modules under Relation.Binary.
See [rigid arguments and common variables](../../../decisions/0860_rigid_argument_scopes.md).

Agda accepted [all 130 Cubical imports](cubical.json). Follow the
[importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with these rows and module name Accepted33. The importer SHA-256 was
`f75239ef7de5cdefffcb1323830299adc5b3ddc0b0fcd230b681636025e86aa6`.
[Local function inference](../../../decisions/0861_where_function_arguments.md)
lets Cubes and Cubes.HLevels pass. After the
[partial application optimization](../../../decisions/0865_partial_comparisons.md)
the combined build also checks both in that order with `--jobs 1` under
the shared default budget.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with five workers.
The isolated manifest and gitlink change accounts for `working_tree: true`
in [the report](upstream/results.json). This source has 1,257 modules.
Keep its results separate from v0.9.

All [126 previous successes](upstream/compare_after.json) still pass.
The [gain since dd2d1c5d](upstream/compare_before.json) is 20.
[Projected paths](../../../decisions/0862_projected_path_inference.md) and
[reflected copatterns](../../../decisions/0866_reflected_copatterns.md)
let Structures.Pointed and Functions.Embedding pass. The other gains are
Codata.M.helper, Cubes and Cubes.HLevels. Agda accepted all 131 imports.
The Accepted33 importer SHA-256 was
`3ca7bee2f19a4bcf17bd8a4fb0aa631e79f041263578e643ffbf11040fbf1a54`.
Of [1,126 rejections](upstream/cubical.json), 468 first reach
Data.Sum.Properties:298 and 393 reach Foundations.Pointed.Homogeneous:44.
No check was incomplete.

## Verification

The [arm64 CI report](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48985615044)
counts 4,490 named tests and 138 modules with tests and safe specifications.
The [instrumented run](coverage.json) reached 36,386 of 37,717 lines and
18,442 of 20,260 branch outcomes with no skipped points. The import
checks compare acceptance. Refinement of the native checker remains open.
