{-# OPTIONS --safe #-}
module resource_pools where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.String using (String; primShowNat; primStringAppend)

-- A pool lends interchangeable items. It tracks how many are free and
-- how many are on loan. It has no information about individual borrowers.
data Event : Set where
  borrow give-back : Event

data Outcome : Set where
  stock : Nat → Nat → Outcome
  none-free none-on-loan : Outcome

-- Replay the log up to its first impossible event.
replay : List Event → Nat → Nat → Outcome
replay [] free held = stock free held
replay (borrow ∷ es) zero held = none-free
replay (borrow ∷ es) (suc free) held = replay es free (suc held)
replay (give-back ∷ es) free zero = none-on-loan
replay (give-back ∷ es) free (suc held) = replay es (suc free) held

-- Moving one item between the two counts preserves their sum.
move : (n m : Nat) → n + suc m ≡ suc n + m
move zero m = refl
move (suc n) m rewrite move n m = refl

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Stop at any prefix that finishes successfully. Its stock accounts
-- for every item the pool started with, including outstanding loans.
conservation : (es : List Event) (free held : Nat) {f h : Nat} →
  replay es free held ≡ stock f h → free + held ≡ f + h
conservation [] free held refl = refl
conservation (borrow ∷ es) zero held ()
conservation (borrow ∷ es) (suc free) held ok =
  trans (sym (move free held)) (conservation es free (suc held) ok)
conservation (give-back ∷ es) free zero ()
conservation (give-back ∷ es) free (suc held) ok =
  trans (move free held) (conservation es (suc free) held ok)

infixr 5 _++_

_++_ : List Event → List Event → List Event
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

resume : Outcome → List Event → Outcome
resume (stock free held) es = replay es free held
resume none-free es = none-free
resume none-on-loan es = none-on-loan

-- We can split the log anywhere. Even a later return cannot repair an
-- earlier failed loan, and a later loan cannot justify an extra return.
split-log : (xs ys : List Event) (free held : Nat) →
  replay (xs ++ ys) free held ≡ resume (replay xs free held) ys
split-log [] ys free held = refl
split-log (borrow ∷ xs) ys zero held = refl
split-log (borrow ∷ xs) ys (suc free) held = split-log xs ys free (suc held)
split-log (give-back ∷ xs) ys free zero = refl
split-log (give-back ∷ xs) ys free (suc held) = split-log xs ys (suc free) held

report : Outcome → String
report (stock free held) =
  primStringAppend (primShowNat free)
    (primStringAppend " free, " (primStringAppend (primShowNat held) " on loan"))
report none-free = "Nothing left to borrow"
report none-on-loan = "Nothing to return"

-- The same log succeeds with two items and fails with one. Try swapping
-- the second loan and the return to see why their order matters.
loans : List Event
loans = borrow ∷ borrow ∷ give-back ∷ []

two-items : String
two-items = report (replay loans 2 0)

one-item : String
one-item = report (replay loans 1 0)

early-return : String
early-return = report (replay (give-back ∷ borrow ∷ []) 1 0)

stock-remains : two-items ≡ "1 free, 1 on loan"
stock-remains = refl

pool-exhausted : one-item ≡ "Nothing left to borrow"
pool-exhausted = refl

extra-return : early-return ≡ "Nothing to return"
extra-return = refl

empty-pool : replay [] 0 0 ≡ stock 0 0
empty-pool = refl
