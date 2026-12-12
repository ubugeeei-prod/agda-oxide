# Package coverage at 643b62b6

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`643b62b6f30a741482463c4b0d9c270f73f5675a`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 27d660db | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,179 / 1,187 | [+1](compare_standard_library.json) | 8 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,425 successes in the [previous run](../2026_12_13_package_coverage_27d660db/README.md)
still pass. The total rose to 1,426. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Environments

[Unit inference after pruning](../../../decisions/0965_pruned_units.md)
lets the unannotated context in `vz` determine the type of a missing
index. The reference, native, cached and projection evaluators checked
all seven definitions of Data.Star.Environment. The
[paired control](../2026_12_13_pruned_units/README.md) measures the
unchanged work of checking Data.Star.Pointer.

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
| Data.List.Scans.Properties | 55 | Conversion of the recursive calls to `go` fails |
| Data.Nat.InfinitelyOften | 97 | Unresolved implicit argument |
| Effect.Monad.Partiality.All | 129 | Index universe check under `--without-K` |
| Relation.Binary.Construct.Union | 80 | Function types fail conversion |

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 successes again observed here.
Agda also double-checked Data.Star.Environment. Across eight reduced
examples, Agda with `--safe --double-check` and all four agx evaluators
accepted the same four and rejected the other four. In particular, a
Boolean index still needs evidence, even when the result ignores its
value. The [AVL dependency limitation](../2026_12_13_package_coverage_27d660db/README.md#source-checks-against-agda-280)
remains open. Agreement on source acceptance does not establish
equivalence of elaborated terms.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at 643b62b6,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

The [earlier full-file check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
of Algebra.AbGroup.Base exhausted its budget after the qualified operator
was resolved. That file is outside the rechecked subset.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49021135245)
ran 4,704 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `e32ebacf17f45d9d7879792eeff5fc98ffbea9bf7d2dff01cf36204466516bc0`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 37,976 of 39,386 lines and 19,442 of 21,448 outcomes across 114 implementations
with no skipped points.
