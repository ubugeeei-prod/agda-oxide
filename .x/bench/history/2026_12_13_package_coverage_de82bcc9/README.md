# Package coverage at de82bcc9

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`de82bcc9bf148f371804b61c7bf3a77a123f7984`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 5618fdd2 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,183 / 1,187 | [+1](compare_standard_library.json) | 4 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,429 successes in the [previous run](../2026_12_13_package_coverage_5618fdd2/README.md)
still pass. The total rose to 1,430. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Countdown

All four evaluators checked the original 85 definitions of
Data.List.Countdown. At lines 71 and 74, the equation in the second
with-pattern fixes the first field of the decision in the first
pattern. [First-field refinement](../../../decisions/0969_first_field_constructor.md)
preserves the proof stored in the other field. A [timing control](../2026_12_13_first_field_constructor/README.md)
uses an explicit record pattern to compare two successful checks.

## Remaining standard library failures

These are the first diagnostics from [each check](standard_library.json).
Locations refer to standard library v2.4. To reproduce one failure, use
`agx check --diagnostics compact --include .x/fixtures/git/standard_library/src .x/fixtures/git/standard_library/src/Codata/Sized/M/Properties.agda`.

| Module | Line | First diagnostic |
| --- | ---: | --- |
| Codata.Musical.Colist.Infinite-merge | 135 | Unsolved constraint |
| Codata.Sized.Colist.Properties | 124 | Ill-formed generated with-function |
| Codata.Sized.M.Properties | 51 | Unresolved implicit argument |
| Effect.Monad.Partiality.All | 129 | Index universe check under `--without-K` |

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 successes again observed here.
Agda double-checked Data.List.Countdown with warnings about indexed
matching in dependencies. On ten reduced examples, Agda and all four
agx modes accepted five and rejected five. The dependent payload
checks with postfix projection. Inferring its implicit parameter
in prefix form remains open.
The [AVL dependency limitation](../2026_12_13_package_coverage_27d660db/README.md#source-checks-against-agda-280)
remains open. Agreement on source acceptance does not establish
equivalence of elaborated terms.

## Sized container inference

The original Codata.Sized.M.Properties fails in agx at line 51. In a
diagnostic copy, bind `{g = g} {f = k}` in the clause of `map-∘` and
pass those arguments to its recursive call. Replace the hole in
`f _ .force` with `position k (position g p)`. Either change alone
leaves an unresolved argument. Together they move the first failure
to line 59. Supplying `Product.proj₂ (alg s) (position f p)` as the
recursive seed of `map-unfold` then lets all four evaluators check
20 definitions. The copy contributes nothing to coverage.

Agda 2.8.0 accepted both versions in ordinary mode. With
`--double-check`, both checks stopped in the imported Codata.Sized.M
at the forced recursive call of `map`. Its size constraints include
`j =< _i_88`, `_i_88 =< _j_92` and `Size.↑ _j_92 =< i`.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at de82bcc9,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

The [earlier full-file check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
of Algebra.AbGroup.Base exhausted its budget after the qualified operator
was resolved. That file is outside the rechecked subset.

## Focused mutation check

At de82bcc9, change [indices.ml](../../../../agda-oxide/semantics/elab/constraints/indices.ml)
one way at a time. Rebuild and run `agda-oxide/semantics/elab/indices_test.exe`
after each change. Repeat with the [extra assertion at 4182ef9e](https://github.com/ubugeeei-prod/agda-oxide/commit/4182ef9e)
that fixing a Boolean tag leaves an independent Boolean payload unknown.

| Change | Original tests | With assertion |
| --- | --- | --- |
| Drop the projection-first equation | Detected | Detected |
| Skip the eta requirement for a nullary replacement | Detected | Detected |
| Reverse the fields of a neutral slot for a nullary replacement | Survived | Detected |
| Keep the original slot for a nullary replacement | Detected | Detected |

The surviving variant let `refl` prove `payload d ≡ true` from
`tag d ≡ true`. Agda 2.8.0 and the four unmodified agx evaluators
reject that proof. Both controls passed all 59 named cases.
These four hand-picked variants measure only this rule.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49023409370)
ran 4,709 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `ab1f83bf751688c944941ea1e8c18252105fb1f96e9a8430e1e37ed5a051eb3f`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 38,032 of 39,445 lines and 19,476 of 21,493 outcomes across 114 implementations
with no skipped points.
