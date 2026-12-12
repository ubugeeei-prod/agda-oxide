# Package coverage at eac6ee15

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`eac6ee1505e6378b5cee1c801436c8d58a6393a5`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 712362ee | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,176 / 1,187 | [+2](compare_standard_library.json) | 11 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,421 successes in the [previous run](../2026_12_13_package_coverage_712362ee/README.md)
still pass. The total rose to 1,423. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Two guarded stream modules

[Deferred field selection](../../../decisions/0962_projection_operands.md)
lets the proof in `cong head eq` determine the record, and lets the stream
in `iterate tail as n` select the correct tail. The reference, native,
cached and projection evaluators agree on
Codata.Guarded.Stream.Relation.Binary.Pointwise (84 definitions) and
Codata.Guarded.Stream.Properties (106 definitions).

The full run includes the concurrent [face readback](../../../decisions/0960_face_operands.md)
and [transport scope](../../../decisions/0961_transport_slots.md) changes.
A separate full run of the projection change at 7813a946, before
integrating transport scope, gave the same sets of accepted modules.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 successes again observed here.
Agda also double-checked Stream.Properties and its Pointwise import
in a copy of standard-library v2.4. The two checkers agree on four
positive and four negative reduced cases. Source acceptance does not
establish equivalence of the elaborated terms.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at eac6ee15,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

The separate full-file check of Algebra.AbGroup.Base at eac6ee15
still exhausted its resource budget (exit 3). One fresh run with
`agx check --include <root> --diagnostics compact <file>` took 15.30
user seconds and 1,133,527,040 bytes of peak RSS during concurrent
testing. The [earlier trace](../2026_12_13_package_coverage_e6d1ad41/README.md#cost-of-the-next-declaration)
isolates the cost of a projected transport.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49018396347)
ran 4,699 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `e32ebacf17f45d9d7879792eeff5fc98ffbea9bf7d2dff01cf36204466516bc0`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 37,873 of 39,280 lines and 19,386 of 21,382 outcomes across 114 implementations
with no skipped points.
