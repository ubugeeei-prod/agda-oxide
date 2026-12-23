{-# OPTIONS --safe --without-K #-}

module numerals where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

-- The digits of a natural number, with separators between them.
data Mark : Set where
  digit : Nat → Mark
  separator : Mark

not : Bool → Bool
not true = false
not false = true

-- `Numerals.digits`: the flag says that a digit has to come next.
digits : Bool → List Mark → Bool
digits need [] = not need
digits need (digit _ ∷ rest) = digits false rest
digits true (separator ∷ rest) = false
digits false (separator ∷ rest) = digits true rest

infixr 5 _++_
_++_ : List Mark → List Mark → List Mark
[] ++ right = right
(mark ∷ left) ++ right = mark ∷ (left ++ right)

-- A numeral never ends with a separator and never has two in a row.
no-final-separator : ∀ need marks →
  digits need (marks ++ (separator ∷ [])) ≡ false
no-final-separator true [] = refl
no-final-separator false [] = refl
no-final-separator need (digit _ ∷ marks) = no-final-separator false marks
no-final-separator true (separator ∷ marks) = refl
no-final-separator false (separator ∷ marks) = no-final-separator true marks

no-double-separator : ∀ need marks rest →
  digits need (marks ++ (separator ∷ separator ∷ rest)) ≡ false
no-double-separator true [] rest = refl
no-double-separator false [] rest = refl
no-double-separator need (digit _ ∷ marks) rest =
  no-double-separator false marks rest
no-double-separator true (separator ∷ marks) rest = refl
no-double-separator false (separator ∷ marks) rest =
  no-double-separator true marks rest

-- `Numerals.read_natural` without its overflow check.
read : Nat → Nat → List Mark → Nat
read base value [] = value
read base value (separator ∷ rest) = read base value rest
read base value (digit next ∷ rest) = read base (base * value + next) rest

without-separators : List Mark → List Mark
without-separators [] = []
without-separators (separator ∷ rest) = without-separators rest
without-separators (digit next ∷ rest) = digit next ∷ without-separators rest

-- Separators do not change the magnitude.
separators-ignored : ∀ base value marks →
  read base value (without-separators marks) ≡ read base value marks
separators-ignored base value [] = refl
separators-ignored base value (separator ∷ rest) =
  separators-ignored base value rest
separators-ignored base value (digit next ∷ rest) =
  separators-ignored base (base * value + next) rest

-- 0b11_01
_ : read 2 0 (digit 1 ∷ digit 1 ∷ separator ∷ digit 0 ∷ digit 1 ∷ []) ≡ 13
_ = refl
