{-# OPTIONS --safe --without-K #-}
module word_select where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

select : ∀ {A : Set} → A → A → Bool → A
select no yes false = no
select no yes true = yes

constant : ∀ {A : Set} (x : A) b → select x x b ≡ x
constant x false = refl
constant x true = refl
