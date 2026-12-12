# Package coverage at 1d6cf44e

The [combined run](results.json) accepted 1,383 of 2,381 modules.
The clean development build at
`1d6cf44ea7061b1bd1d08bb9de070cb56a960954` ran on Darwin arm64.
Each source starts a fresh checker with its imports, a 30-second timeout
and a 65,536-byte limit per stream. Other work ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since e7a0f386 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,138 / 1,187 | [+5](compare_standard_library.json) | 49 | 0 |
| Cubical v0.9 | 142 / 1,091 | [+8](compare_cubical.json) | 949 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,370 previous successes still pass. Three standard library modules
passed with warnings. The [fixture suite](../../../fixtures/conformance_test.ml)
checks the definition counts of all 13 additions as of 648a7970.
Rerunning the additions together by package with `--jobs 4` and
`--eval-mode` set to reference, cached, native and projection produced
the same output as the individual checks in each case.

- [Deferring record patterns](../../../decisions/0893_record_pattern_domains.md)
  until the family of the second field is known lets BagAndSetEquality
  and two WithK modules check.
- [Hidden dot patterns](../../../decisions/0894_dotted_hidden_patterns.md)
  and [generalized suspensions](../../../decisions/0901_generalized_suspensions.md)
  unblock Effect.Monad.Partiality and its instances. Partiality.All
  still fails the without-K check at line 129.
- [Using later field laws](../../../decisions/0896_copattern_laws.md)
  determines the arguments of composition in Constructions.BinProduct
  and Displayed.BinProduct.
- AssocNat.Base, AssocList.Base, FreeComMonoids.Base and both
  SetCoequalizer roots previously stopped on higher inductive patterns.
  Structures.Transfer stopped on a match with an unresolved type.

Ten more roots now reach the [original square endpoint](../../../decisions/0705_square_endpoint_oracle.md),
bringing the total to 740. Six previously stopped in BinProduct, three
in FreeComMonoids.Base and one in AssocList.Base.

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 142 Cubical modules listed as successes in
[cubical.json](cubical.json). Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted39. The importer SHA-256 was
`a731994fcfd53834e26c14fb5469f34c2e726d8ec1af551e8323e4a21e680f09`.
These checks establish agreement on source acceptance under the library
flags. Adding Agda's optional `--double-check` for the two new BinProduct
roots stops in Foundations.Prelude at 588:39. The reduced examples passed
double checking. Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 91 | 0 |
| [e7a0f386](upstream/compare_after.json) | 192 | 10 | 0 |

Of [1,257 roots](upstream/cubical.json), 202 passed, 1,055 were rejected and
none were incomplete. Agda accepted all 202 imports under the library flags.
The Accepted39 importer SHA-256 was
`ca6b1119d5b4eab4ab8156a0ae3cd9b20d1d33faa9b35083355fdc310ed57f2b`.

[Rebuilding the outer constructors](../../../decisions/0900_nested_path_fields.md)
when splitting an inner path lets Functions.Logic check all 55 definitions.
Previously 181 roots stopped at line 212.
[Checking recursive square splits](../../../decisions/0902_recursive_square_splits.md)
advances HITs.SetTruncation.Properties past line 36, the previous first
failure for 573 roots. The [face proof](../../../decisions/0895_square_split_faces.md)
keeps the other coordinate generic when restricting each side.
The prefix through line 90 checks seven definitions in all four agx
evaluators. The declaration of δ on line 105 is now the first failure for 650
roots. Another 93 stop at Relation.Binary.Properties line 75.

## Reduced constructor case

Agda 2.8.0 accepts this module with `--no-libraries --double-check`.
agx accepts the prefix through ε and rejects the declaration of δ as
unsupported. Removing the computation test and replacing `cong η p` by
`ε a b p` gives the same split between the checkers. Reversing the path
with `cong η (λ i → p (primINeg i))` makes Agda reject the endpoint
because b and a need not agree. Keep these diagnostic copies outside the
package counts.

```agda
{-# OPTIONS --cubical --safe #-}
module TestDelta where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)
{-# INLINE cong #-}
data H (A : Set) : Set where
  η : A → H A
  ε : (a b : A) → a ≡ b → η a ≡ η b
  δ : (a b : A) (p : a ≡ b) → ε a b p ≡ cong η p
test : {A : Set} (a b : A) (p : a ≡ b) (j : I) → δ a b p i1 j ≡ η (p j)
test a b p j k = η (p j)
```

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48994019755)
ran 4,570 named tests and verified safe specifications and tests for 138
modules. The [instrumented run](coverage.json) covered 36,848 of 38,193
lines and 18,739 of 20,612 branch outcomes in 114 implementations,
with zero skipped points. The [corpus mutations](../../../decisions/0898_corpus_report_metadata.md)
show 175 detections at 249 sites, up from 164 on the same collector.

[Variable lookup](../2026_12_13_environment_gaps/README.md) reduced median
wall time on Data.Rational.Solver by 1.29% and raised it on Cubes.Dependent
by 0.68%. [Square splits](../2026_12_13_square_split_faces/README.md)
added 320 KiB of median peak RSS on the path control. The
[suspension stress test](../2026_12_13_generalized_suspensions/README.md)
shows the cost of capturing additional parameters.
