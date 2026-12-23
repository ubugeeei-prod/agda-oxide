{-# OPTIONS --safe --without-K #-}

module unify_singleton_types where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)

-- A record whose fields all have singleton types is a singleton. The type of
-- a later field is read at the unique value of the earlier one.
record Unique (A : Set) : Set where
  constructor unique
  field
    value : A
    all : (x : A) → x ≡ value

unit : Unique ⊤
unit = unique tt (λ _ → refl)

pair : {A : Set} {B : A → Set} →
       Unique A → ((x : A) → Unique (B x)) → Unique (Σ A B)
pair {A} {B} first second = unique (a , Unique.value (second a)) all
  where
  a = Unique.value first

  at : {x : A} → x ≡ a → (y : B x) →
       _≡_ {A = Σ A B} (x , y) (a , Unique.value (second a))
  at refl y = under (Unique.all (second a) y)
    where
    under : ∀ {y z : B a} → y ≡ z → _≡_ {A = Σ A B} (a , y) (a , z)
    under refl = refl

  all : (p : Σ A B) → p ≡ (a , Unique.value (second a))
  all (x , y) = at (Unique.all first x) y

-- A function into a singleton agrees with the constant function at a fresh
-- variable. The converter takes this as equality of the functions.
function : {A : Set} {B : A → Set} (values : (x : A) → Unique (B x)) →
           (f : (x : A) → B x) → (x : A) → f x ≡ Unique.value (values x)
function values f x = Unique.all (values x) (f x)
