{-# OPTIONS --safe --without-K --erased-cubical #-}

module abstraction_endpoints where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat)
import Agda.Builtin.Equality as Eq

record Box : Set where
  field value : Bool
open Box using (value)

read : Box → Nat → Bool
read d n with value d
... | true = true
... | false = false

data Wrapper : Set where
  use : (Nat → Bool) → Wrapper

-- Abstract both endpoints through the application. The projection
-- becomes visible when read receives its last argument.
retr : (d : Box) → use (read d) ≡ use (read d)
retr d i with value d
... | true = use (λ _ → true)
... | false = use (λ _ → false)

-- Only the proof type changes when the scrutinee is refined.
keep : (x y : Bool) → x Eq.≡ y → Bool → Bool
keep x y q b = b

inspect : (f : Bool → Bool) (x : Bool) → true ≡ true
inspect f x i with f x in eq
... | true  = keep (f x) true eq true
... | false = keep (f x) false eq true
