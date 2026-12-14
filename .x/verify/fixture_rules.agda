{-# OPTIONS --safe --without-K #-}

module fixture_rules where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The dump generator emits one rule for every fixture and every dump kind,
-- fixture by fixture. No pair is dropped or repeated, so the rule count is
-- the product of the two counts.

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ rest) = suc (length rest)

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data Pair (A B : Set) : Set where
  _,_ : A → B → Pair A B

pairs-with : {A B : Set} → A → List B → List (Pair A B)
pairs-with fixture [] = []
pairs-with fixture (kind ∷ kinds) = (fixture , kind) ∷ pairs-with fixture kinds

rules : {A B : Set} → List A → List B → List (Pair A B)
rules [] kinds = []
rules (fixture ∷ fixtures) kinds = pairs-with fixture kinds ++ rules fixtures kinds

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

length-pairs : {A B : Set} (fixture : A) (kinds : List B) →
  length (pairs-with fixture kinds) ≡ length kinds
length-pairs fixture [] = refl
length-pairs fixture (kind ∷ kinds) = cong-suc (length-pairs fixture kinds)

length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong-suc (length-++ xs ys)

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong-+ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
cong-+ refl refl = refl

rule-count : {A B : Set} (fixtures : List A) (kinds : List B) →
  length (rules fixtures kinds) ≡ length fixtures * length kinds
rule-count [] kinds = refl
rule-count (fixture ∷ fixtures) kinds =
  trans (length-++ (pairs-with fixture kinds) (rules fixtures kinds))
    (cong-+ (length-pairs fixture kinds) (rule-count fixtures kinds))

-- The model abstracts each rule to its pair. The text of the rules and the
-- dependencies of feature cases are covered by the executable cases.
