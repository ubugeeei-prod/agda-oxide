module prefix_sums where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _+_)

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Emit each running total. The incoming total is available when the
-- input starts partway through a larger batch.
scan : Nat → List Nat → List Nat
scan total [] = []
scan total (x ∷ xs) = (total + x) ∷ scan (total + x) xs

finish : Nat → List Nat → Nat
finish total [] = total
finish total (x ∷ xs) = finish (total + x) xs

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Each batch can be processed with the total left by the previous batch.
scan-append : (total : Nat) (xs ys : List Nat) →
  scan total (xs ++ ys) ≡ scan total xs ++ scan (finish total xs) ys
scan-append total [] ys = refl
scan-append total (x ∷ xs) ys =
  cong (λ rest → (total + x) ∷ rest) (scan-append (total + x) xs ys)

one-batch : scan 0 (3 ∷ 1 ∷ 4 ∷ []) ≡ (3 ∷ 4 ∷ 8 ∷ [])
one-batch = refl

resumed-batch : scan (finish 0 (3 ∷ 1 ∷ [])) (4 ∷ []) ≡ (8 ∷ [])
resumed-batch = refl

resumed-total : Nat
resumed-total = finish (finish 0 (3 ∷ 1 ∷ [])) (4 ∷ [])

resumed-total-correct : resumed-total ≡ 8
resumed-total-correct = refl
