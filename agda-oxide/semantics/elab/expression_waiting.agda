{-# OPTIONS --safe --without-K #-}

module expression_waiting where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The second operand determines the family of the first operand's
-- record pattern. The equality then determines its first field.
module RecordPattern where
  apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → Σ ℕ P → ℕ
  apply f pair = f pair

  witness : Σ ℕ (λ n → n ≡ zero)
  witness = zero , refl

  result : ℕ
  result = (apply (λ { (_ , refl) → 1 })) witness

  computes : result ≡ 1
  computes = refl

-- Both split variables have an unknown carrier until the later operands
-- determine it. The inferred clause function still reduces on two inputs.
module HiddenSplits where
  apply : {A : Set} → ({x y : A} → x ≡ x) → (x y : A) → x ≡ x
  apply f n m = f {n} {m}

  witness : (n m : ℕ) → n ≡ n
  witness n m = apply
    (λ { {zero} {zero} → refl
       ; {zero} {suc y} → refl
       ; {suc x} {zero} → refl
       ; {suc x} {suc y} → refl })
    n m

  computes : ∀ n m → witness (suc n) (suc m) ≡ refl
  computes n m = refl

at-zero : ({n : ℕ} → ℕ → ℕ) → ℕ
at-zero f = f {2} 0

omitted-pattern : at-zero (λ { zero → 1 ; (suc n) → n }) ≡ 1
omitted-pattern = refl

-- The last operand fixes the map before splitting the equality.
-- The second branch is empty only for a map reflecting zero.
module DeferredAbsurd where
  data Flag : Set where
    z w : Flag

  data Tag (tr : Flag → Flag) : Set where
    tag : Tag tr

  step : {tr : Flag → Flag} →
         ((p : Flag) → tr p ≡ z → p ≡ z) →
         Tag tr → (p : Flag) → tr p ≡ z → p ≡ z
  step f tag p eq = f p eq

  _$_ : {A B : Set} → (A → B) → A → B
  f $ a = f a

  token : Tag (λ p → p)
  token = tag

  reflects = step (λ where z _ → refl; w ()) $ token

  computes : reflects z refl ≡ refl
  computes = refl
