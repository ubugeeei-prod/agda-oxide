# Pinned library checks at 8daf687e

Use the [combined run](results.json) for the three packages in the
project README. The clean Darwin arm64 development build at
`8daf687e13ca5d3506130f60d55a716aae67c75a` ran each module with
its imports in a new process. The deadline was 30 seconds with
65,536 bytes per stream. Other verification ran concurrently.
Use these records for checker outcomes and separate paired controls
for performance measurements.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 10 --output .tools/packages
```

## Outcome changes

| Package | Accepted | Gain since 9cc34da5 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| [Standard library](compare_standard_library.json) | 1,109 / 1,187 | +7 | 78 | 0 |
| [Cubical](compare_cubical.json) | 124 / 1,091 | +3 | 967 | 0 |
| [agda2hs](compare_agda2hs.json) | 103 / 103 | 0 | 0 | 0 |
| Total | 1,336 / 2,381 | +10 | 1,045 | 0 |

All 1,326 previous successes still pass. Three standard library successes
printed warnings. An independent run at `42f04c39` gave the same outcome
for every file.

Run `./x corpus compare NAME BEFORE .tools/packages` for each package.
The previous [three-package snapshot](../2026_12_12_package_coverage_9cc34da5/README.md)
used eight workers. The reported changes compare the same paths, pins,
options, deadline and output limits. The cumulative comparisons in the
project README retain the earlier baselines at c4bb382e for the standard
library and Cubical and f1c96972 for agda2hs.

### Standard library v2.4

- Four Fresh modules now use the earlier
  [signature scope](../../../decisions/0835_mutual_signature_scope.md)
  through the end of the mutual block.
- Two AVL modules infer a [local pair constructor](../../../decisions/0840_local_constructor_inference.md)
  from a later use. The two higher importers still stop in
  Map.Membership.Propositional.Properties at line 60.
- [Sharing closed record arguments](../../../decisions/0836_closed_record_arguments.md)
  lets Data.Rational.Solver check all 59 definitions under the original
  step limit. It previously exhausted that limit. The reduced example and
  controls are in the [comparison](../2026_12_12_closed_record_arguments/README.md).

Agda 2.8.0 accepted [all 1,187 pinned roots](../2026_12_12_package_coverage_9cc34da5/upstream.md)
across two importers. Ordinary checking is the upstream reference.
Additional double checking passed for the solver and AVL insertion.
For the AVL parent the extra check stopped in the HeadTail dependency.

### Cubical v0.9

Agda 2.8.0 accepted a module importing [all 124 successes](cubical.json).
Use the [previous import procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the accepted paths from this run. The SHA-256 of Accepted.agda was
`0fabb29ce1c9438b8767b93c7bfdf3f76587db3efbd731c3fbad10296797f41f`.

[Iterated paths](../../../decisions/0839_higher_paths.md) cover the base
modules of GroupoidTruncation and 2GroupoidTruncation. A
[reversed edge](../../../decisions/0842_closed_squares.md) covers the base
of KleinBottle. All three pass in the four agx evaluators. To check them
independently with Agda 2.8.0, copy each base file to a fresh module name,
change its module header and prepend `{-# OPTIONS --double-check #-}`.
Use the library flags and leave the imported modules unchanged. All three
passed. This local option avoids imposing double checking on Prelude.

The [record projection](../../../decisions/0834_postfix_record_parameters.md)
and [path inference](../../../decisions/0844_nested_path_assignment.md)
fixes advance six Slice roots from line 100 to 157 and then 264.
The remaining transport mismatch still counts as a rejection.

The [square corner model](../../../decisions/0837_square_corner_conversion.md)
distinguishes the endpoints involved in Equiv.Properties. The proof is
about an open-term model. It does not establish a soundness result for
either implementation. The fixture and its corner are unchanged.

### agda2hs v1.4

The [Agda 2.8.0 observations](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv)
use the same pinned sources. All 103 passed with the manifest options,
and 65 passed with the extra upstream double check.

## Collector checks

A successful source check now requires the complete success line for
the requested file. A zero exit with a truncated line or extra output
is a process failure. [Focused mutation testing](../../../decisions/0838_complete_corpus_summaries.md)
covers row classification and reporting. Neither the definition count
nor a positive verdict establishes equivalence of elaborated terms.

## Native verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48980256274)
ran 4,450 named cases. The arm64 report covers 138 modules with tests and
safe Agda specifications. The separate [instrumented build](coverage.json)
reached 36,182 of 37,513 lines and 18,308 of 20,131 branch outcomes across
114 implementations. No instrumentation points were skipped.
