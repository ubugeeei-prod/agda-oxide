# Package coverage at 5b691046

The [combined run](results.json) accepted 1,360 of 2,381 modules.
The clean development build at
`5b69104607097cda09daac55f1e79fae2e2ecd5a` ran on Darwin arm64.
Each source starts a fresh checker with its imports, a 30-second timeout
and a 65,536-byte limit per stream. Other work ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 84d4194d | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,126 / 1,187 | [+4](compare_standard_library.json) | 61 | 0 |
| Cubical v0.9 | 131 / 1,091 | [0](compare_cubical.json) | 960 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,356 previous successes still pass. Three standard library modules
passed with warnings. The new successes are Data.Trie, Data.Trie.NonEmpty,
Data.Vec.Functional.Relation.Unary.All.Properties and
Data.List.Relation.Binary.Sublist.Propositional.Example.UniqueBoundVariables.
The [fixture suite](../../../fixtures/conformance_test.ml) checks the
definition count for each one. See [inline positivity](../../../decisions/0870_inline_application_positivity.md)
and [scope restriction](../../../decisions/0876_product_scope.md).

A first pass at 67975cc2 exhausted the checker budget on
Cubical.Foundations.Cubes. [Restricting universe transport](../../../decisions/0880_bounded_universe_transport.md)
restored its 42 definitions under the same budget. On v0.9, 729 roots still
reach the [original square endpoint](../../../decisions/0705_square_endpoint_oracle.md).

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 131 Cubical modules listed as successes in
[cubical.json](cubical.json). Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted37. The importer SHA-256 was
`ee6598f5e7a27141f34fc92969fa937c2b61d26b853463c10c12f471dde6fa97`.
These checks establish agreement on source acceptance. Equivalence of
elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 65 | 0 |
| [84d4194d](upstream/compare_after.json) | 144 | 32 | 0 |

Of [1,257 roots](upstream/cubical.json), 176 passed, 1,081 were rejected and
none were incomplete. Agda accepted all 176 imports under the library flags.
The Accepted37 importer SHA-256 was
`761706fec975c5fee0bb38128e3efb57acbc17599c652b44cbb6a58059fca4f4`. Keep this
checkout separate from the pinned results.

The gains include [Bool.Properties](../../../decisions/0877_hidden_pattern_lambdas.md),
[Nat.Order](../../../decisions/0876_product_scope.md),
[Nat.Order.Inductive](../../../decisions/0879_instance_blocker.md),
[Maybe.Properties](../../../decisions/0881_singleton_neutrals.md)
and [FinData.Properties](../../../decisions/0882_pending_summand.md).
The remaining failures include 778 roots with the first diagnostic in
HITs.PropositionalTruncation.Properties at line 38.

To isolate this shared failure, copy that file through line 35, renaming
the module to ObserveUnary. Agda and agx both check the unary recursor.
Extend the copy through line 40 as ObserveBinary. Agda checks rec2 while
agx rejects the second higher inductive split. In a third copy replace
the second recursive call's final z on line 39 with y. Agda reports
UnequalTerms at the right endpoint. The [direct split rule](../../../decisions/0695_recursive_path_splits.md)
must preserve that boundary when extended to nested patterns. None of
these diagnostic copies contribute to coverage.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48989773059)
ran 4,524 named tests and verified safe specifications and tests for 138
modules. The [instrumented run](coverage.json) covered 36,595 of 37,933
lines and 18,588 of 20,434 branch outcomes in 114 implementations,
with zero skipped points. See the [mutation results](../../../decisions/0873_corpus_warning_lines.md)
for the stricter handling of warning lines.
