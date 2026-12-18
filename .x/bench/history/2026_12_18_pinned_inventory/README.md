# Coverage of the 52 pinned projects at edd0e7b41

The [manifest](../../../fixtures/manifest.json) selects **12,343** distinct
tracked paths across 52 repositories. The cumulative lower bound is
**6,714 / 12,343 (54.40%)**. Fourteen repositories have a recorded
success for every path. The figures combine runs at different revisions.

| Pinned inventory | Checked | Paths |
| --- | ---: | ---: |
| [Standard library v2.4](../2026_12_15_package_replay/README.md#standard-library-v24) | 1,187 | 1,187 |
| [Cubical v0.9](../2026_12_14_function_lines/cubical.json) | 172 | 1,091 |
| [agda-categories](../2026_12_16_spans_properties/categories.txt) | 485 | 502 |
| [agda2hs v1.4](../2026_12_13_package_coverage_014ef8eb/cumulative_agda2hs.json) | 103 | 103 |
| [Agda 2.8.0 primitive sources](agda.json) | 10 | 36 |
| [47 additional projects](../2026_12_18_abt_well_scoped/README.md#coverage-by-project) | 4,757 | 9,424 |

## Counting the paths

For each repository, list tracked sources under its coverage roots,
using the configured extensions or the default `.agda`. Prefix paths
with their fixture directory and count each once. All 4,757 paths
in the [additional ledger](../2026_12_18_abt_well_scoped/current.txt)
belong to this inventory. The 47 per-project totals agree with it.

The [separate upstream Cubical run](../2026_12_17_cubical_cw_resize/README.md)
uses another revision. The [v0.9 corner](../../../decisions/0705_square_endpoint_oracle.md)
remains checked as written. Owned library sources live outside these
52 fixture repositories. The agda-categories count follows the
[correction](../2026_12_17_deferred_calls/README.md#correction).

## Primitive replay

The corpus collector ran the release executable built from 68ee28e4d
with `--fixture agda --jobs 2` and the default limits. Its SHA-256 was
`336d613550fe08f440d7bc010bd3293c8ad2fb344ea42b5f48299407a70b5ca1`.
All 36 processes completed. Safe mode rejected 19 files at COMPILE
pragmas and six at postulates. Agda.Primitive had a duplicate builtin
binding. Keep these direct checks separate from the
[36 builtin import checks](../../../decisions/1007_primitive_sources_and_imports.md).
