# Package coverage at 066084a8

The [combined run](results.json) accepted 1,392 of 2,381 modules on
Darwin arm64 at `066084a8066e6220091544cfcaaf32e8d85dbf03`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. Other builds
ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 938e98dc | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,145 / 1,187 | [+2](compare_standard_library.json) | 42 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

The [previous run](../2026_12_13_package_coverage_938e98dc/README.md)
had 1,143 standard library successes. [Preserving evidence during
narrowing](../../../decisions/0916_narrowed_evidence.md) adds
Data.Digit.Properties and Data.Nat.Show.Properties, four definitions
each. No previous success was lost. Three standard library modules
passed with warnings. Cubical v0.9 still has 745 first failures
at the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md).

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted45. The importer SHA-256 was
`d9ec377429b26418e1f14a30f6b123e6df52efa6d501a41fd8c8504b8bdd282b`.
These checks establish source acceptance under the library flags.
Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 120 | 0 |
| [938e98dc](upstream/compare_after.json) | 210 | 21 | 0 |

Of [1,257 roots](upstream/cubical.json), 231 passed, 1,026 were rejected and
none were incomplete. Agda accepted all 231 imports. The Accepted45
importer SHA-256 was
`e09cf179fd4a1bfecfcf707c1f6e6d6797f54752b393276b2ae5dfad4f48c3e6`.

The [reflected projections](../../../decisions/0915_projected_arguments.md)
fix lets Reflection.RecordEquiv check all 73 definitions. Its
[Agda model](../../../decisions/0917_reflected_copattern_spines.md)
proves that grouping and peeling preserve argument order. The
[relation level](../../../decisions/0918_relation_path_levels.md)
and [pair inference](../../../decisions/0919_inferred_pairs.md)
changes let Relation.Binary.Properties and Displayed.Function check
59 and 73 definitions respectively.

At f4f89f36, 230 modules passed. Data.IterativeSets.Identity exhausted
the evaluation depth limit. [Selecting a sibling field](../../../decisions/0920_sibling_projection.md)
lets its seven definitions check at the original limits. Checking
all 21 new successes together with two workers produced identical
output in reference, native, cached and projection modes. The
[case binder change](../../../decisions/0921_case_argument_bindings.md)
preserved every verdict from 2c5d319c on both checkouts.

### Auxiliary definitions in macros

Of the remaining rejections, 628 first reach Displayed.Auto line 360.
Reflection.Base.makeAuxiliaryDef creates a name, declares its type,
defines the body and returns a reference. Agda 2.8.0 accepts the
following reduction with `--safe --double-check`. It rejects removing
`defineFun` and changing the result in the equality to 2. agx stops
at `freshName` in all three cases. Supporting the reduction still
leaves the question of how to restore constraints when `catchTC`
runs a handler.

```agda
{-# OPTIONS --safe #-}
module Aux where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
macro
  make : Term → TC ⊤
  make hole =
    bindTC (checkType unknown unknown) λ value →
    bindTC (freshName "aux") λ name →
    bindTC (declareDef (vArg name) (def (quote Nat) [])) λ _ →
    bindTC (defineFun name (clause [] [] value ∷ [])) λ _ →
    bindTC (unify hole (def name [])) λ _ →
    unify value (lit (nat 3))
result : Nat
result = make
ok : result ≡ 3
ok = refl
```

### A named module on a field clause

Another 35 rejections first reach HITs.SetQuotients.Properties
at line 82. Passing the enclosing `allow_named` flag to field helpers
advanced that file to an ambiguous constructor on line 361. The trial
also accepted this invalid forward reference. Agda 2.8.0 reports
`NotInScope` on `Field.answer`. Checking the two `run` clauses as one
helper made the module visible too early.

```agda
{-# OPTIONS --safe #-}
module FieldEarly where
open import Agda.Builtin.Nat
record Box : Set where
  field run : Nat → Nat
        other : Nat
open Box
box : Box
box .run zero = 0
box .other = Field.answer 3
box .run (suc n) = answer module Field where
  answer : Nat
  answer = 5
```

In the opposite direction, Agda accepts the following export. The
trial rejected `Outer.Field.answer` because the generated helper is
private. Preserve the enclosing definition's visibility and the
source order across fields before supporting these modules. The
trial is excluded from all counts.

```agda
{-# OPTIONS --safe #-}
module FieldExport where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
record Box : Set where
  field run : Nat → Nat
open Box
module Outer where
  box : Nat → Box
  box n .run x = answer module Field where
    answer : Nat
    answer = n + x

byName : Outer.Field.answer 3 2 ≡ 5
byName = refl
```

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49002075635)
ran 4,618 named tests. All four agx evaluators checked the 138
safe specifications with identical output. The [instrumented run](coverage.json)
covered 37,146 of 38,510 lines and 18,926 of 20,844 branch outcomes
in 114 implementations with zero skipped points. See the paired controls
for [reflected arguments](../2026_12_13_projected_arguments/README.md),
[narrowed evidence](../2026_12_13_narrowed_evidence/README.md),
[relation levels](../2026_12_13_relation_path_levels/README.md),
[pair inference](../2026_12_13_inferred_pairs/README.md) and
[sibling projection](../2026_12_13_sibling_projection/README.md).
