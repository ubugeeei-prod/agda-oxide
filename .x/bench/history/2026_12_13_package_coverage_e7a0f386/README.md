# Package coverage at e7a0f386

The [combined run](results.json) accepted 1,370 of 2,381 modules.
The clean development build at
`e7a0f3868a804c397af788c8dd5691bb2f7c383b` ran on Darwin arm64.
Each source starts a fresh checker with its imports, a 30-second timeout
and a 65,536-byte limit per stream. Other work ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 5b691046 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,133 / 1,187 | [+7](compare_standard_library.json) | 54 | 0 |
| Cubical v0.9 | 134 / 1,091 | [+3](compare_cubical.json) | 957 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,360 previous successes still pass. Three standard library modules
passed with warnings. The [fixture suite](../../../fixtures/conformance_test.ml)
checks the definition counts of all ten additions. The final test for
M.Bisimilarity landed in fc0cca59.

- [Refined projection types](../../../decisions/0883_refined_projection_types.md)
  unblock Data.Product.Function.Dependent.Setoid and two WithK modules.
  The combined run also checks Codata.Sized.M.Bisimilarity, which previously
  stopped at a mismatch between the positions of two first projections.
- [Size polarity](../../../decisions/0884_inferred_size_polarity.md)
  accounts for Stream.Bisimilarity, Stream.Properties and Colist.Bisimilarity.
- [Transport through constant families](../../../decisions/0885_constant_field_families.md)
  handles Structures.Product. [Coinductive input projections](../../../decisions/0891_coinductive_path_projections.md)
  handle MRecord and Coalgebras.

On v0.9, 730 roots reach the [original square endpoint](../../../decisions/0705_square_endpoint_oracle.md).
The count rose by one because Experiments.List now passes its earlier
failure in Structures.Product.

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 134 Cubical modules listed as successes in
[cubical.json](cubical.json). Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted38. The importer SHA-256 was
`2aa77e82429995ce00e806d918252606b9eea209688bfaffca42aa6eaf7eec4c`.
These checks establish agreement on source acceptance. Equivalence of
elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 81 | 0 |
| [5b691046](upstream/compare_after.json) | 176 | 16 | 0 |

Of [1,257 roots](upstream/cubical.json), 192 passed, 1,065 were rejected and
none were incomplete. Agda accepted all 192 imports under the library flags.
The Accepted38 importer SHA-256 was
`713eb71ad3bdf0848163049db479740a6541528319a64662c3970629c567a0c2`. Keep this
checkout separate from the pinned results.

The previous run stopped at line 38 of HITs.PropositionalTruncation.Properties
for 778 roots. The module now checks all 163 definitions. The three
steps were [nested point splits](../../../decisions/0889_nested_path_splits.md),
[projections on function paths](../../../decisions/0890_function_path_copatterns.md)
and [path inference at a stuck call](../../../decisions/0892_rigid_path_assignment.md).
The [argument selection proof](../../../decisions/0886_nested_owner_arguments.md)
models which slots survive a split.

Of the remaining rejections, 573 first reach line 36 of
HITs.SetTruncation.Properties and 181 reach line 212 of Functions.Logic.
The first needs a square constructor split. The second splits a path
inside a field of an earlier constructor.

To reproduce the square case, copy HITs/SetTruncation/Properties.agda
through line 33, changing the module name to ObservePoint. Both checkers
accept this prefix. Extend it through line 38 as ObserveSquare.
Agda accepts the recursor. For ObserveWrongEdge, replace the second
congruence argument q by p on line 38. At i1, Agda requires q j to
equal p j for arbitrary j and rejects the definition. Checking only
the corners would miss this difference. agx reports both versions
as unsupported. These diagnostic copies are outside the package run.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48991690075)
ran 4,548 named tests and verified safe specifications and tests for 138
modules. The [instrumented run](coverage.json) covered 36,656 of 38,003
lines and 18,637 of 20,491 branch outcomes in 114 implementations,
with zero skipped points. See the [mutation results](../../../decisions/0888_dashboard_pairs.md)
for paired dashboard measurements.
