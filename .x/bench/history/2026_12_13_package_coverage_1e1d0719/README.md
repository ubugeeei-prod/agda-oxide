# Package coverage at 1e1d0719

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`1e1d071930c326a4d97eea853bf587475e81b318`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 1f83aadc | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 161 / 1,091 | [+1](compare_cubical.json) | 930 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,450 successes in the [previous run](../2026_12_13_package_coverage_1f83aadc/README.md)
still pass. The combined total rose to 1,451. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 1f83aadc byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

[Reciprocal level bounds](../../../decisions/0988_generalized_level_bounds.md)
now determine the implicit level in HITs.FreeGroupoid.GroupoidActions.
All 23 definitions check. Its parent still reaches Equiv.Properties.
See the [paired measurements](../2026_12_13_generalized_level_bounds/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
161 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`5d025ecaca11781dd03437d3e140ab557cad37204cb7e5323525357252f08db3`).

Among the remaining 930 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 10 stop at 8 distinct file and line pairs.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 161 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted85 (SHA-256
`e8050396d49ae8100221c59d2b41977bdff882170a700486bcc692fe0bee64a4`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run `unify_test.exe` before and after each single edit to
`absorb_level_maximum` on 46554c85 with the level changes.
All 164 cases passed on the original and restored builds. Each
mutant compiled and failed an assertion.

| Mutation | Result |
| --- | --- |
| Replace conjunction with disjunction at the end of the parameter prefix | Solved an unsupported spine |
| Invert equality between frozen parameter identities | Missed the valid projection |
| Admit equal consecutive parameter indices | Solved a repeated parameter spine |

Agda 2.8.0 with double checking and all four agx modes accepted both
orders of the reciprocal bounds. They rejected two one-sided cases
and a successor constraint. See the [source tests](../../../../agda-oxide/semantics/elab/constraints/metas_test.ml)
and [unifier tests](../../../../agda-oxide/semantics/core/unify/unify_test.ml).

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [339 roots checked at 1f83aadc](../2026_12_13_package_coverage_1f83aadc/README.md#separate-upstream-cubical-checks)
and the new module above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 340 passed at 1e1d0719.
Agda also accepted an importer of those 340 modules, in the same
order with module name Accepted85 (SHA-256
`842c20f6e97a4c6001ac1105efe2976b3a152532f8af07f2fd72d38e40746f0e`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49033469962)
ran 4,737 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `32e33055f96af6eedbc287dc4df0cc6b39906931de6ffe552edca31a258da77e`).
The [GeneralizedLevels example](../../../../agda-oxide/semantics/core/unify/unify.agda)
checks the inferred witness by reduction. Native refinement remains open.
The [instrumented run](coverage.json) covered 38,414 of 39,845 lines and 19,714 of 21,772 outcomes
across 114 implementations with no skipped points.
