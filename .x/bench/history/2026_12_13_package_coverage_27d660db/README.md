# Package coverage at 27d660db

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`27d660dbee4f5dee9ec9706dd96687269d458add`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since eac6ee15 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,178 / 1,187 | [+2](compare_standard_library.json) | 9 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,423 successes in the [previous run](../2026_12_13_package_coverage_eac6ee15/README.md)
still pass. The total rose to 1,425. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## AVL membership proofs

[Relation inference and constructor recognition](../../../decisions/0964_avl_membership.md)
allow the map and set proofs to check with their original implicit arguments.
The reference, native, cached and projection evaluators each checked
Data.Tree.AVL.Map.Membership.Propositional.Properties (157 definitions)
and Data.Tree.AVL.Sets.Membership.Properties (101 definitions).
The first attempt (6076090f) lost 247 previously accepted roots at
Data.Nat.DivMod:497. The restricted trial restored all of them.
The [control](../2026_12_13_avl_membership/README.md) measures a dependency
that both versions already checked.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
The [Cubical importer](../2026_12_13_package_coverage_e6d1ad41/README.md#source-checks-against-agda-280)
covered exactly the 144 successes again observed here.
Agda's ordinary check of the AVL set proof and its imports succeeded.
An additional `--double-check` run stopped at line 72 of the imported
HeadTail proof. Both checkers agreed on all thirteen reduced cases, including
seven rejections, with double checking enabled in Agda. Agreement on
source acceptance does not establish equivalence of elaborated terms.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. All 323 passed again in a batch at 27d660db,
following the [previous procedure](../2026_12_13_package_coverage_e6d1ad41/README.md#separate-upstream-cubical-checks).
This subset does not update the full-run total.

The [earlier full-file check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
of Algebra.AbGroup.Base exhausted its budget after the qualified operator
was resolved. That file is outside the rechecked subset.

## Focused mutation check

Hold `expression.ml` at 27d660db and compare `expression_test.ml` at
6076090f and 27d660db. Use `Mutate.sites ~first:1` on the implementation,
select lines 32–105 (`specialize_relation`), instrument with
`Mutate.instrument` and build `expression_test.exe` with `Mirror.build`
and two Dune jobs. Run once without a mutation and once per site with
`AGX_MUTANT` set and a five-second limit.

Both native and instrumented controls passed. Detections rose from
14 to **17 of 31** with no lost detections, skipped sites, signals or
timeouts. The new tests caught accepting a missing second premise
(site 27), skipping one surplus parameter (33) and returning the proof
without its arguments (37). Sites 12, 15, 17, 19–23, 26, 29, 30, 32,
41 and 42 survived. These include index guards, accounting for work,
the diagnostic origin and registration of type obligations.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49020430504)
ran 4,703 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `e32ebacf17f45d9d7879792eeff5fc98ffbea9bf7d2dff01cf36204466516bc0`).
Native refinement remains open. The [instrumented run](coverage.json)
covered 37,968 of 39,377 lines and 19,434 of 21,438 outcomes across 114 implementations
with no skipped points.
