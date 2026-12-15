{-# OPTIONS --safe --without-K #-}

module eval_primitives where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Agda.Builtin.String.Properties
  using (primStringToListInjective; primStringFromListInjective)
open import Agda.Builtin.Strict using (primForce; primForceLemma)
open import Agda.Builtin.Word using (Word64; primWord64FromNat; primWord64ToNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)

-- A numeral has a ready head. A variable needs the propositional witness.
strict-ready : ∀ (f : ℕ → ℕ) → primForce 2 f ≡ f 2
strict-ready f = refl

strict-witness : ∀ (x : ℕ) (f : ℕ → ℕ) → primForce x f ≡ f x
strict-witness x f = primForceLemma x f

word-zero : primWord64ToNat (primWord64FromNat 0) ≡ 0
word-zero = refl

word-low-boundary : primWord64ToNat (primWord64FromNat 4294967295) ≡ 4294967295
word-low-boundary = refl

word-high-boundary : primWord64ToNat (primWord64FromNat 4294967296) ≡ 4294967296
word-high-boundary = refl

word-tagged-maximum : primWord64ToNat (primWord64FromNat 4611686018427387903) ≡ 4611686018427387903
word-tagged-maximum = refl

word-injective-refl : ∀ (word : Word64) →
  primWord64ToNatInjective word word refl ≡ refl
word-injective-refl word = refl

char-code : primCharToNat 'λ' ≡ 955
char-code = refl

char-injective-refl : ∀ (char : Char) →
  primCharToNatInjective char char refl ≡ refl
char-injective-refl char = refl

string-to-list-injective-refl : ∀ (text : String) →
  primStringToListInjective text text refl ≡ refl
string-to-list-injective-refl text = refl

string-from-list-injective-refl : ∀ (chars : List Char) →
  primStringFromListInjective chars chars refl ≡ refl
string-from-list-injective-refl chars = refl

string-list-round-trip : primStringFromList (primStringToList "λ😀") ≡ "λ😀"
string-list-round-trip = refl

list-string-round-trip : primStringToList (primStringFromList ('λ' ∷ [])) ≡ ('λ' ∷ [])
list-string-round-trip = refl

------------------------------------------------------------------------
-- Erasing equality evidence

-- The evaluator compares normal endpoint syntax. This model starts with
-- the equality evidence of a successful comparison and proves the two
-- outcomes using ordinary equality elimination.
module EraseEquality where
  data Comparison {a} {A : Set a} (x y : A) : Set a where
    equal : x ≡ y → Comparison x y
    stuck : Comparison x y

  erase : ∀ {a} {A : Set a} {x y : A} →
    Comparison x y → (proof : x ≡ y) → x ≡ y
  erase (equal refl) _ = refl
  erase stuck proof = proof

  same-endpoints : ∀ {a} {A : Set a} {x : A} (proof : x ≡ x) →
    erase (equal refl) proof ≡ refl
  same-endpoints proof = refl

  waits-for-endpoints : ∀ {a} {A : Set a} {x y : A} (proof : x ≡ y) →
    erase stuck proof ≡ proof
  waits-for-endpoints proof = refl
