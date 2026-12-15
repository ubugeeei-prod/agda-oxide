# Package coverage at db30e29e

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`db30e29e7a1fb02a36c3d606ec45685798882617`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 01e4d24d | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 168 / 1,091 | [+1](compare_cubical.json) | 923 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,457 successes in the [previous run](../2026_12_13_package_coverage_01e4d24d/README.md)
still pass. The combined total rose to 1,458. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 01e4d24d byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

[Open transport levels](../../../decisions/0999_open_transport_levels.md)
and inference of a projected path allow Structures.Parameterized to
check all five definitions. See the
[paired measurements](../2026_12_13_open_transport_levels/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
168 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`25c3fa29426462d6f654d9ed54851b1f00e38ca3c9a72c3647aceea9ca813e70`).

Among the remaining 923 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other three stop in Foundations.HLevels.Extend (65:19),
Modalities.Lex (260:37) and Categories.Instances.Discrete (53:52).

See the [previous diagnostic run without the option](../2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead).
The pinned checks retain all source flags.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 168 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted90 (SHA-256
`1958f5de2f23aa26d8199f8c4901d739f72ec73924df75eb5097a0328341985f`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run the rename, heads and elab tests with the fix on the same
implementation as `62e743f8`. The three suites passed before mutation
and after restoration. Each change compiled and failed its own test.

| Mutation | Result |
| --- | --- |
| Swap the domain and codomain transports | [Rejected the dependent law](../../../../agda-oxide/semantics/elab/driver/elab_test.ml) |
| Retain levels outside a solution's scope | [Failed the restricted spine comparison](../../../../agda-oxide/semantics/core/rename/rename_test.ml) |
| Require both path scheduling conditions | [Rejected a valid projection](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml) |

Agda 2.8.0 with double checking and all four agx modes agreed on
dependent transport, an ordinary arrow and a projected path. They
rejected dropping either transport and selecting the wrong endpoint.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [346 roots checked at 01e4d24d](../2026_12_13_package_coverage_01e4d24d/README.md#separate-upstream-cubical-checks)
and the new module above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 347 passed.
Agda also accepted an importer of those 347 modules in the same
order with module name Accepted90 (SHA-256
`43de422d1a02d2c5fda6c6d15f795931f0d34a4b576a8d52f4609456481c5e34`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset. See also the [separate samples of work to exhaustion](../../../decisions/0992_conversion_samples.md).

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49040298836)
ran 4,750 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `8293bb090ca5c10b36ed8bbe69a7473a35cbd3b698ce9074dc4649ea7d565e9b`).
The [TransportLevels proof](../../../../agda-oxide/semantics/core/rename/rename.agda)
recovers both variables from a successfully reindexed level pair.
Native refinement remains open.
The [instrumented run](coverage.json) covered 38,631 of 40,058 lines and 19,880 of 21,942 outcomes
across 114 implementations with no skipped points.
