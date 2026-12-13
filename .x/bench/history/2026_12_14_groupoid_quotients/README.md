# Groupoid quotients

The [combined inventory](checked.txt) extends [775 checked files](../2026_12_14_qualified_sections/checked.txt)
with three unmodified modules from Cubical f92da774, bringing the
lower bound to 778 of 1,257 (61.89%). The [square parameter check](../../../decisions/1198_square_parameters.md)
resolves the hidden relation before classifying the moving side.
The earlier checker stopped at Base line 19.

| Module under Cubical.HITs | Definitions |
| --- | ---: |
| GroupoidQuotients.Base | 6 |
| GroupoidQuotients.Properties | 8 |
| GroupoidQuotients | 0 |

Run `ag2o check --eval-mode MODE --jobs 1 --diagnostics compact --include ROOT FILE`
on each original file with the default budgets. All three passed in
reference, cached, native and projection modes with CLI SHA-256
`f3a0cb2e301451f8510ed841fbada13b2c8c6cb4cdbcf07d95cbef98db59acb9`.
Agda 2.8.0 also checked the public importer and its dependencies
with the library flags. RezkCompletion.Construction still encounters
an unresolved argument in WeakEquivalence at 63:49.

## Equal-output control

Use Apple Silicon with the pinned OxCaml compiler. Build 776 corresponds
to `ffc29073` and 779 adds decisions 1198 and 1199. The explicit witness
already supplied the carrier on both builds. Save this example as
`explicit.agda` and run `ag2o check --no-libraries --jobs 1 --diagnostics compact explicit.agda`
under `/usr/bin/time -lp`. Both check five definitions. Agda 2.8.0
also accepted the example with `--no-libraries --double-check`.

```agda
{-# OPTIONS --safe --cubical #-}
module explicit where
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Primitive.Cubical using (I; i0; i1)
data D (A : Set) {R : A → A → Set} (t : (a b c : A) → R a b → R b c → R a c) : Set where
  pt : (a : A) → D A t
  edge : {a b : A} → R a b → pt a ≡ pt b
  fill : {a b c : A} (r : R a b) (s : R b c) →
         PathP (λ j → pt a ≡ edge {t = t} s j) (edge r) (edge (t a b c r s))
module _ (A : Set) {R : A → A → Set} (t : (a b c : A) → R a b → R b c → R a c)
         {a b c : A} (r : R a b) (s : R b c) where
  moving : (i : I) → fill {t = t} r s i i1 ≡ edge s i
  moving i j = edge s i
```

After one warmup and [five pairs](explicit.csv), median instructions
rose from 43,702,315 to 43,906,499 and median peak RSS rose from
10,076,160 to 10,141,696 bytes. These include process startup.
