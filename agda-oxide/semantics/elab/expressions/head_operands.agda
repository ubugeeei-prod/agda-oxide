{-# OPTIONS --safe --without-K #-}

module head_operands where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)

module NestedLambda where
  data Box (A : Set) : Set where
    box : A → Box A

  map : {A B : Set} → (A → B) → Box A → Box B
  map f (box x) = box (f x)

  apply : {A B : Set} → (A → B) → A → B
  apply f x = f x

  -- The box tells us that p takes an implicit natural number.
  run : Box ({n : ℕ} → n ≡ zero → ℕ) → Box ℕ
  run q = apply (map (λ p → p refl)) q

  computes : ∀ k → run (box (λ _ → k)) ≡ box k
  computes k = refl

module NestedCopattern where
  record R (A : Set) : Set where
    no-eta-equality
    field force : A
  open R using (force)

  data Witness : Bool → Set where
    witness : (x : Bool) → Witness x

  data Family : (Bool → R Bool) → Set where
    pack : ∀ {f} → (Σ Bool λ _ → (b : Bool) → R (Witness (force (f b)))) → Family f

  wrap : Bool → R Bool
  wrap b .force = b

  test : (g : Bool → Bool) → Family (λ b → wrap (g b))
  test g = pack (true , λ where b .force → witness (g _))

  view : ∀ {f} → Family f → (b : Bool) → Witness (force (f b))
  view (pack (_ , p)) b = force (p b)

  computes : (g : Bool → Bool) (b : Bool) → view (test g) b ≡ witness (g b)
  computes g b = refl

-- A later proof determines that f accepts the whole environment.
module HiddenEnvironment where
  Env : Set
  Env = {index : ℕ} → index ≡ index → ℕ

  extend : ℕ → ℕ → Env
  extend x y {index} _ = y

  apply : {A B : Set} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
  apply f refl = refl

  lift : {g h : Env → ℕ} → g ≡ h →
         (λ (x y : ℕ) → g (extend x y)) ≡ (λ x y → h (extend x y))
  lift p = apply (λ f x y → f (extend x y)) p

  computes : {g : Env → ℕ} → lift {g} refl ≡ refl
  computes = refl

module PartialMap where
  _$_ : {A : Set} {B : A → Set} → ((x : A) → B x) → (x : A) → B x
  f $ x = f x

  cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
  cong f refl = refl

  data Tag : ℕ → ℕ → ℕ → Set where
  Env : Set
  Env = {i : ℕ} → (a b : ℕ) → Tag i a b

  law : {g h : Env} → _≡_ {A = Env} g h → g {zero} zero zero ≡ h {zero} zero zero
  law p = cong (λ f → f _ _) $ p

  computes : (g : Env) → law {g} refl ≡ refl
  computes g = refl
