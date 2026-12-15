# Package coverage at 1f83aadc

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`1f83aadc24752b5bcdaf8fdf1a419f9da5aae8e5`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 2febab2e | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 160 / 1,091 | [+2](compare_cubical.json) | 931 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,448 successes in the [previous run](../2026_12_13_package_coverage_2febab2e/README.md)
still pass. The combined total rose to 1,450. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 2febab2e byte for byte. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

[Nested corners and path applications](../../../decisions/0986_path_occurrences.md)
allow the coherence square of Experiments.HAEquivInt.Base to check.
The implementation adds eight definitions and its public re-export
adds none. See the [paired measurements](../2026_12_13_path_occurrences/README.md).

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
160 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`d15e129e3224e27d527841286570fdd105adb349f021f4c28b7029f5a1642bc1`).

Among the remaining 931 rejections, 746 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 12 stop at 9 distinct file and line pairs.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 160 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted84 (SHA-256
`57e10b6d19096928fb58ea8349ec80640651db068407ccecae3baecfbd054f7f`).

The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Run `datatypes_test.exe` and `positivity_test.exe` before and after
each single edit to the elaborator on a3f70080 with the path changes.
All 103 cases passed on the original and restored builds. Each mutant
compiled and failed an assertion.

| Mutation | Result |
| --- | --- |
| Skip the constructor in Positivity.scan for path application | Accepted a negative occurrence in the loop argument |
| Skip the interval expression in the same case | Accepted a negative occurrence in the coordinate |
| Require a field in the unary child case of Datatypes.endpoint | Rejected the coherence square |

Agda 2.8.0 with double checking and all four agx modes agreed on
three successes and seven rejections in the reduced source checks.
The [positivity tests](../../../../agda-oxide/semantics/elab/datatypes/positivity_test.ml)
and [datatype tests](../../../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
cover the negative occurrences and all four side computations.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [337 roots checked at 2febab2e](../2026_12_13_package_coverage_2febab2e/README.md#separate-upstream-cubical-checks)
and the two new modules above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 339 passed at 1f83aadc.
Agda also accepted an importer of those 339 modules, in the same
order with module name Accepted84 (SHA-256
`288d3ac7ec390fbc900b7eac90b9253efe845435961299d7bbbb7d7cd5441745`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_cubical_sharing/README.md)
remains outside this subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49032343958)
ran 4,732 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `2025f3eb3e7334485e12e50e3832af1233077a2bb654d8fa06042882093aab0b`).
The [proof for applied constructors](../../../../agda-oxide/semantics/elab/datatypes/positivity.agda)
models occurrence composition. Native refinement remains open.
The [instrumented run](coverage.json) covered 38,379 of 39,810 lines and 19,676 of 21,731 outcomes
across 114 implementations with no skipped points.
