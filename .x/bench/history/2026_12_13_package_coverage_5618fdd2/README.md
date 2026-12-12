# Package coverage at 5618fdd2

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`5618fdd28d3808704b0ad0487f3f948a671eb7ab`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 643b62b6 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,182 / 1,187 | [+3](compare_standard_library.json) | 5 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,426 successes in the [previous run](../2026_12_13_package_coverage_643b62b6/README.md)
still pass. The total rose to 1,429. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Three new standard library successes

All four agx evaluators checked each file with its imports.

| Module | Definitions | Change |
| --- | ---: | --- |
| Data.Nat.InfinitelyOften | 36 | [Infer a witness using a sibling field](../../../decisions/0967_sibling_argument.md) |
| Data.List.Scans.Properties | 8 | [Ignore unused captures of lifted lets](../../../decisions/0968_unused_captures.md) |
| Relation.Binary.Construct.Union | 14 | [Infer the missing operands of sections from the result](../../../decisions/0966_section_operand_domains.md) |

The paired checks cover [witness inference](../2026_12_13_sibling_argument/README.md),
[recursive calls](../2026_12_13_unused_captures/README.md) and
[section planning](../2026_12_13_section_operand_domains/README.md).

## Remaining standard library failures

These are the first diagnostics from [each check](standard_library.json).
Locations refer to standard library v2.4. To reproduce one failure, use
`agx check --diagnostics compact --include .x/fixtures/git/standard_library/src .x/fixtures/git/standard_library/src/Data/List/Countdown.agda`.

| Module | Line | First diagnostic |
| --- | ---: | --- |
| Codata.Musical.Colist.Infinite-merge | 135 | Unsolved constraint |
| Codata.Sized.Colist.Properties | 124 | Ill-formed generated with-function |
| Codata.Sized.M.Properties | 51 | Unresolved implicit argument |
| Data.List.Countdown | 71 | Cannot decide if `refl` applies to `true ≟ w .does` |
| Effect.Monad.Partiality.All | 129 | Index universe check under `--without-K` |

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 successes again observed here.
Agda also double-checked all three newly accepted modules. In the
reduced cases, both checkers still reject swapped injections and a
witness depending on the wrong field. They also reject a previously
accepted hole in `g _ y = g x y` when `g` ignores the first argument.
The [AVL dependency limitation](../2026_12_13_package_coverage_27d660db/README.md#source-checks-against-agda-280)
remains open. Agreement on source acceptance does not establish
equivalence of elaborated terms.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at 5618fdd2,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

The [earlier full-file check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
of Algebra.AbGroup.Base exhausted its budget after the qualified operator
was resolved. That file is outside the rechecked subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49022846311)
ran 4,708 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `078312b57c66c4ee8f458bec9c5ee8a8b5c1af34ab6891935f9d01c8cece1abf`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 38,010 of 39,420 lines and 19,467 of 21,476 outcomes across 114 implementations
with no skipped points.
