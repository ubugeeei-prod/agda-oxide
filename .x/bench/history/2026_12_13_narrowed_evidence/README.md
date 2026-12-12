# Checking dependent composition with inferred endpoints

Compare `c86edecf` with decision 0916 on Darwin arm64 using
OxCaml `5.4.0+ox` and the Dune development profile. Give the
irrelevant witnesses explicitly and infer the relevant endpoints
under composition's hidden binder. This exercises narrowing on
ordinary goals and permits equal checks on both versions. The
corresponding implicit witnesses in `unify.agda` require the fix.

Write `_build/digit_bench.agda` as follows, repeating the last four
lines with suffixes 0 through 23. Agda 2.8.0 accepts the source.

```agda
{-# OPTIONS --safe --without-K #-}
module digit_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
f : ℕ → .Bool → ℕ
f zero _ = zero
f (suc n) p = suc (f n p)

back : ∀ n .(p : Bool) → f n p ≡ n
back zero _ = refl
back (suc n) p rewrite back n p = refl

compose : {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
          (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → (x : A) → C (g x)
compose f g x = f (g x)

injective : .(p q : Bool) → (n m : ℕ) → f n p ≡ f m q → n ≡ m
injective p q n m rewrite back n p | back m q = λ eq → eq

identity : (i j : ℕ) → i ≡ j → i ≡ j
identity i j eq = eq

test0 : (n m : ℕ) → f n true ≡ f m false → n ≡ m
test0 n m = compose (injective true false _ _) (identity _ _)
computes0 : test0 0 0 refl ≡ refl
computes0 = refl
```

Run fresh `agx check --jobs 1` processes with 16 copies of this path
under `/usr/bin/time -lp`. Alternate binary order and discard one
warm-up pair. All runs exited successfully and reported 56
definitions for each input.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.06 | 0.06 |
| User seconds | 0.04 | 0.04 |
| Maximum RSS in bytes | 20,529,152 | 20,709,376 |
| Retired instructions | 566,561,573 | 566,730,314 |

Peak RSS rose 176 KiB at the median and retired instructions rose
0.03%. Median wall and user times stayed equal at this resolution.
