# Package coverage at 10bdd8e9

The [combined run](results.json) accepted 1,408 of 2,381 modules on
Darwin arm64 at `10bdd8e91e21fc69f49fb1645e1e50ea770ddf78`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. The upstream
comparison and native coverage ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 7 --output .tools/packages
```

| Package | Accepted | Gain since bc3dd2dc | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,161 / 1,187 | [+12](compare_standard_library.json) | 24 | 2 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

No previous success was lost. Three standard library modules passed with
warnings. The [previous run](../2026_12_13_package_coverage_bc3dd2dc/README.md)
had 21 roots blocked on IO.Base. Keeping [marked functions sealed](../../../decisions/0938_non_terminating_functions.md)
let 12 pass. Three reach a relevance error in System.Random and four
encounter ambiguous instances. System.Clock and Test.Golden exhausted
the checker budget. Both corpus commands report incomplete runs.
In Cubical v0.9, 745 roots still stop at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md).

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted52. The importer SHA-256 was
`7029927c0dff15db01a5e458d7dfc929cebc09e7ebbfdb89b6102319c10372fc`.
These comparisons establish source acceptance under the library flags.
Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with eight workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 209 | 0 |
| [bc3dd2dc](upstream/compare_after.json) | 285 | 35 | 0 |

Of [1,257 roots](upstream/cubical.json), 320 passed, 936 were rejected
and [Woset.Simulation](../../../decisions/0939_woset_projection.md) exhausted
the budget. Agda accepted all 320 imports. The Accepted52 importer SHA-256 was
`3a5b57e56ebe05d8f40a9828b2fe62733b364162a2cd30d0cd25e81f777bec74`.

[Normalising partial applications](../../../decisions/0944_partial_normalisation.md)
let Algebra.Monoid.Base check all 138 definitions. Thirty additions are
in Algebra and five in Tactics.MonoidSolver. Checking the 35 additions
together with two workers produced identical output in reference,
native, cached and projection modes. The [separate lambda probe](../2026_12_13_package_coverage_bc3dd2dc/README.md#the-next-record-macro)
using IsMonoidHom directly still disagrees with Agda.

537 roots first stop at Algebra.Group.MorphismProperties line 110.
Keep lines 10–32 and 110–111, adjusting the module name. Agda accepts
the declaration. agx leaves a metavariable unsolved. Binding the levels
and groups explicitly before the function argument, or passing
`{G = G} {H = H}` to isInIm, lets both checkers accept it.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49010597696)
ran 4,675 named tests. Agda [double-checked](../../../decisions/0946_double_check_specifications.md)
the 138 safe specifications. The four agx evaluators agreed on the
same sources. The [instrumented run](coverage.json) covered 37,603 of
39,013 lines and 19,178 of 21,147 outcomes with no skipped points.
The [level tests](../../../decisions/0940_reciprocal_bound_tests.md)
detected 55 of 71 mutations. Separate repairs prevent treating a
[let variable as a defined name](../../../decisions/0943_let_quotation.md)
or [a lifted let as quoted syntax](../../../decisions/0945_quoted_let_values.md).
