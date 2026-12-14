{-# OPTIONS --safe --without-K #-}
-- feature: with_abstraction/pattern lambdas use the source clause context
-- expect: accept
module ch23_withabstraction.ex31_list_decision where

-- The first branch refines both list heads and tails. The final branch
-- keeps the heads independent when its pattern lambda checks list equality.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Empty : Set where

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → Empty) → Dec A

lists : {A : Set} → ((x y : A) → Dec (x ≡ y)) → (xs ys : List A) → Dec (xs ≡ ys)
lists eq [] [] = yes refl
lists eq [] (d ∷ ds) = no (λ ())
lists eq (c ∷ cs) [] = no (λ ())
lists eq (c ∷ cs) (d ∷ ds) with eq c d | lists eq cs ds
... | yes refl | yes refl = yes refl
... | no unequal | _ = no (λ { refl → unequal refl })
... | yes proof | no unequal = no (λ { refl → unequal refl })

boolDecision : (x y : Bool) → Dec (x ≡ y)
boolDecision false false = yes refl
boolDecision false true = no (λ ())
boolDecision true false = no (λ ())
boolDecision true true = yes refl

agrees : ∀ {P : Set} → Dec P → Bool
agrees (yes _) = true
agrees (no _) = false

same : agrees (lists boolDecision (true ∷ false ∷ []) (true ∷ false ∷ [])) ≡ true
same = refl

differentHeads : agrees (lists boolDecision (false ∷ []) (true ∷ [])) ≡ false
differentHeads = refl

differentTails : agrees (lists boolDecision (true ∷ false ∷ []) (true ∷ true ∷ [])) ≡ false
differentTails = refl
