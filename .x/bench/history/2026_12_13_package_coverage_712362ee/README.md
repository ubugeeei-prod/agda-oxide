# Package coverage at 712362ee

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`712362ee39d2d8d7deb4491e868bde11fa90861b`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since e6d1ad41 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,174 / 1,187 | [+7](compare_standard_library.json) | 13 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,414 successes in the [previous run](../2026_12_13_package_coverage_e6d1ad41/README.md)
still pass. The total rose to 1,421. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Seven standard library modules

The reference, native, cached and projection evaluators returned identical
output for these seven roots in a batch with four workers.

| Change | Modules and definition counts |
| --- | --- |
| [Captured evidence in dotted lets](../../../decisions/0957_dotted_let_values.md) | System.Random (38), Effect.Monad.Random (93), Effect.Monad.Random.Instances (26) |
| [Constructor parameter dependencies](../../../decisions/0958_constructor_parameter_dependencies.md) | Reflection.AnnotatedAST (78), Reflection.AnnotatedAST.Free (8) |
| [Sized constructor equations](../../../decisions/0959_sized_constructor_fields.md) | Data.W.Sized (9), Data.Container.Fixpoints.Sized (2) |

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [previous Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 successes again observed here.

Agda also accepted the seven new sources in targeted checks. The Random
importer used `--guardedness --sized-types --rewriting` and `--double-check`.
The [reflection check](../2026_12_13_constructor_parameter_dependencies/README.md)
used the package descriptor. The sized modules use sized types outside
the safe fragment. This compares source acceptance. Equivalence of the
elaborated terms remains open.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at 712362ee,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49017225010)
ran 4,695 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `14b43b99526846cf7c3140ac527b96d286cbe309fb4e391a04390ca6a3add299`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 37,789 of 39,195 lines and 19,323 of 21,311 outcomes across
114 implementations with no skipped points.
