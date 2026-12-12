# Package coverage at 0e7c76de

The [combined run](results.json) accepted 1,390 of 2,381 modules on
Darwin arm64 at `0e7c76de59a7d3784db07d1056b4a943cd7495d3`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. Other builds
ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 1d6cf44e | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,143 / 1,187 | [+5](compare_standard_library.json) | 44 | 0 |
| Cubical v0.9 | 144 / 1,091 | [+2](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,383 previous successes still pass. Three standard library modules
passed with warnings. The [fixture suite](../../../fixtures/conformance_test.ml)
checks all seven additions as of 6ce70052. Rechecking them together
by package with `--jobs 4` gave identical definition counts in reference,
native, cached and projection modes.

- [Comparing the first field domains](../../../decisions/0903_shared_record_indices.md)
  lets Data.Container.Indexed.Relation.Binary.Pointwise, its properties
  and Equality.Setoid check.
- [Detecting a rigid tail](../../../decisions/0905_rigid_string_tails.md)
  lets Text.Pretty.Core and Text.Pretty check.
- [Transport of independent fields](../../../decisions/0904_applied_field_transport.md)
  lets Slice.Base and Opposite check. Five more roots reach the
  [original square endpoint](../../../decisions/0705_square_endpoint_oracle.md),
  bringing the count to 745.

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted40. The importer SHA-256 was
`d768b49a57263d8e8f9000788cc503b8432022158dcaeabdea2efac51c88817b`.
These checks establish source acceptance under the library flags.
Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 92 | 0 |
| [1d6cf44e](upstream/compare_after.json) | 202 | 1 | 0 |

Of [1,257 roots](upstream/cubical.json), 203 passed, 1,054 were rejected and
none were incomplete. Agda accepted all 203 imports. The Accepted40
importer SHA-256 was
`4c005eb7337231ebf4470bb5d2f58ab8f254d04f1edb8c1dc58d338875ae4a99`.

The new success is HITs.S2.Base. Its surface is a square with two
reflexive edges. The [computed edge rule](../../../decisions/0909_computed_square_edges.md)
also admits δ in HITs.SetTruncation.Properties at line 105.
[Checking all six cube faces](../../../decisions/0910_recursive_cube_splits.md)
takes that file through the eliminators on lines 118 and 134.

The first failure for 651 roots is now line 146. The binder p in a
family is applied to an interval before the argument r can supply
its path type. Agda accepts the following reduction with double
checking. agx reports `P a !=< P (p i0)`. In a diagnostic copy of
the library, supplying `{A = η a ≡ η b}` before the two B arguments
at lines 146 and 157 moves the failure to line 307. The package runs
use the original files.

```agda
{-# OPTIONS --safe --cubical #-}
module CheckFamily where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
apply : {A : Set} {B : A → Set} (x : A) → B x → B x
apply x y = y
module _ {D : Set} {a b : D} (P : D → Set) (x : P a) (y : P b)
         (r : a ≡ b) (pr : PathP (λ i → P (r i)) x y) where
  keep : PathP (λ i → P (r i)) x y
  keep = apply {B = λ p → PathP (λ i → P (p i)) x y} r pr
```

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48996436227)
ran 4,597 named tests. All four agx evaluators also checked the 138
safe specifications with identical output. The [instrumented run](coverage.json)
covered 36,987 of 38,342 lines and 18,828 of 20,732 branch outcomes
in 114 implementations with zero skipped points.
[Ignored library inputs](../../../decisions/0908_ignored_libraries.md)
now prevent publication of a pinned report. The collector tests detected
181 of 250 mutations, up from 175 on the same implementation.

[UTF-8 validation](../2026_12_13_validated_text/README.md) shortened the
Text.of_string operation on four modules. Whole checks did not show
a corresponding speedup. [Cube checks](../2026_12_13_computed_square_edges/README.md#elimination)
used 1.13% fewer instructions at equal median wall time on ObserveDelta.
