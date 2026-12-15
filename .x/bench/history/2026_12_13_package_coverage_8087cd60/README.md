# Package coverage at 8087cd60

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`8087cd60ca9ca4ceb291ca8670c02d40135d279c`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 37d1d3c3 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 166 / 1,091 | [+3](compare_cubical.json) | 925 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,453 successes in the [previous run](../2026_12_13_package_coverage_37d1d3c3/README.md)
still pass. The combined total rose to 1,456. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 37d1d3c3 byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

[Guarded path checks](../../../decisions/0995_guarded_paths.md)
allow Codata.Stream.Properties (64 definitions), its re-export
Codata.Stream and Codata.Containers.CoinductiveContainers (40 definitions).
See the [paired measurements](../2026_12_13_guarded_paths/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
166 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`13ef34a97e21721f80d7f8dcc5535f67ebb2a8442be135db2438ce43bbe21d9f`).

Among the remaining 925 rejections, 747 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 5 stop at 5 distinct file and line pairs.

See the [previous diagnostic run without the option](../2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead).
The pinned checks retain all source flags.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 166 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted88 (SHA-256
`ac560d76c8a6a8b437c8392f846e5c800ef97dc3a9fa93ef9c1d8a0ef92464ec`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run the [copattern](../../../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
and [termination](../../../../agda-oxide/semantics/elab/datatypes/termination_test.ml)
tests with the guarded path changes on 66125f4b. All 85 cases passed
before and after the isolated mutations. Each mutation compiled and
failed a new assertion.

| Mutation | Result |
| --- | --- |
| Discard queued coinductive faces | Accepted an incorrect endpoint |
| Add consumed projections to the guard count | Accepted a recursive observation |
| Insert a second interval column into the structural mask | Rejected valid descent |

Agda 2.8.0 with double checking and all four agx modes agreed on
two positive and nine negative examples. These covered nested paths,
local declarations, incorrect heads and tails, and recursive calls
with a cancelled guard or without a smaller argument.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [342 roots checked at 37d1d3c3](../2026_12_13_package_coverage_37d1d3c3/README.md#separate-upstream-cubical-checks)
and the three new modules above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 345 passed.
Agda also accepted an importer of those 345 modules in the same
order with module name Accepted88 (SHA-256
`6b1e35202f936efc77210c7d26579974fed0aadd3b114464bbba7250e284d778`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset. See also the [separate samples of work to exhaustion](../../../decisions/0992_conversion_samples.md).

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49037514395)
ran 4,744 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `7e35a49227eebe09b382cc5dd23f032daf9c1540d5952cd748a46e30c6a0ee09`).
The [GuardDepth proof](../../../../agda-oxide/semantics/elab/datatypes/termination.agda)
checks strict decrease for observations with a common remaining budget.
Native refinement remains open.
The [instrumented run](coverage.json) covered 38,535 of 39,959 lines and 19,811 of 21,866 outcomes
across 114 implementations with no skipped points.
