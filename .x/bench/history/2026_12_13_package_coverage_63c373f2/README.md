# Package coverage at 63c373f2

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`63c373f2da8f7c8046a83f8b4147d19399ae76b4`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 8dc89982 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 155 / 1,091 | [+6](compare_cubical.json) | 936 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,439 successes in the [previous run](../2026_12_13_package_coverage_8dc89982/README.md)
still pass. The combined total rose to 1,445. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 8dc89982 byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

Each change gained an implementation module and its public re-export.
The re-exports add no local definitions.

| Module | Definitions | Change | Paired measurements |
| --- | ---: | --- | --- |
| HITs.GroupoidTruncation.Properties | 12 | [Recognize descent in inferred faces](../../../decisions/0978_inferred_cube_faces.md) | [Written arguments](../2026_12_13_inferred_cube_faces/README.md) |
| HITs.2GroupoidTruncation.Properties | 12 | [Check each coordinate of a higher cell](../../../decisions/0979_higher_cells.md) | [Recursive cube](../2026_12_13_higher_cells/README.md) |
| HITs.Interval.Base | 10 | [Split a function path argument](../../../decisions/0980_function_path_split.md) | [Local helper](../2026_12_13_function_path_split/README.md) |

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
155 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`4c5f1917403c58ea2abc56c203c0cb87d2ccd0d80c207b08d5d9a966be1eaf6b`).

Among the remaining 936 rejections, 746 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 17 stop at 12 distinct file and line pairs.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 155 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted79 (SHA-256
`1be529d855efef5e31335a03a31651bb523bc4df8328485246f1b227dfb25a6c`).

Agda double-checked the reduced cube, higher cell and function path
examples. The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Build and run `datatypes_test.exe` after each single edit to 63c373f2.
All three mutants compiled and failed an assertion. All 53 cases
passed before the edits and after restoring the original files.

| Mutation | Result |
| --- | --- |
| Replace `(slot, endpoint x, endpoint y) :: p.boundaries` with a singleton in Clauses | Accepted a wrong outer endpoint in a function path |
| Drop the first element of `List.rev coordinates` before checking higher faces | Accepted a wrong cube face |
| Change `leaf != env` to `leaf == env` in Termination.path_field | Rejected a decreasing call in an inferred cube face |

This small, hand-picked set covers two false acceptances and a
false rejection. The [eight independent face tests](../../../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
also vary the Agda input while keeping the checker unchanged.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [328 roots checked at 8dc89982](../2026_12_13_package_coverage_8dc89982/README.md#separate-upstream-cubical-checks)
and the six new modules above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 334 passed at 63c373f2.
Agda also accepted an importer of those 334 modules, in the same
order with module name Accepted79 (SHA-256
`fa1b98f3be3fbaa45dcb7af786d2706376a7acbf3f8060afc3633e16211735a9`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
exhausted its budget and is outside this subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49028944726)
ran 4,723 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `088d1c603a126ab22f8b3beb5d9f31209ec886e946db8f7e0328321b5300f618`).
The [coordinate order proof](../../../../agda-oxide/semantics/core/eval/eval.agda)
covers binding and lookup in the model. Native refinement remains open.
The [instrumented run](coverage.json) covered 38,224 of 39,654 lines and 19,582 of 21,637 outcomes across
114 implementations with no skipped points.
