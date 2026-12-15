module decidable_logic where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

data ⊤ : Set where
  unit : ⊤

data Both (P Q : Set) : Set where
  pair : P → Q → Both P Q

data Either (P Q : Set) : Set where
  first : P → Either P Q
  second : Q → Either P Q

data Dec (P : Set) : Set where
  yes : P → Dec P
  no : (P → ⊥) → Dec P

data Formula : Set where
  atom : Bool → Formula
  both either : Formula → Formula → Formula
  neg : Formula → Formula

Meaning : Formula → Set
Meaning (atom false) = ⊥
Meaning (atom true) = ⊤
Meaning (both p q) = Both (Meaning p) (Meaning q)
Meaning (either p q) = Either (Meaning p) (Meaning q)
Meaning (neg p) = Meaning p → ⊥

decideBoth : {P Q : Set} → Dec P → Dec Q → Dec (Both P Q)
decideBoth (yes p) (yes q) = yes (pair p q)
decideBoth (yes p) (no nq) = no (λ { (pair _ q) → nq q })
decideBoth (no np) _ = no (λ { (pair p _) → np p })

decideEither : {P Q : Set} → Dec P → Dec Q → Dec (Either P Q)
decideEither (yes p) _ = yes (first p)
decideEither (no np) (yes q) = yes (second q)
decideEither (no np) (no nq) = no (λ { (first p) → np p ; (second q) → nq q })

decideNeg : {P : Set} → Dec P → Dec (P → ⊥)
decideNeg (yes p) = no (λ np → np p)
decideNeg (no np) = yes np

-- Both outcomes carry evidence, and the type ties that evidence to the input.
decide : (formula : Formula) → Dec (Meaning formula)
decide (atom false) = no (λ impossible → impossible)
decide (atom true) = yes unit
decide (both p q) = decideBoth (decide p) (decide q)
decide (either p q) = decideEither (decide p) (decide q)
decide (neg p) = decideNeg (decide p)

accepted : {P : Set} → Dec P → Bool
accepted (yes _) = true
accepted (no _) = false

disjunction : Bool
disjunction = accepted (decide (either (atom false) (neg (atom false))))

conjunction : Bool
conjunction = accepted (decide (both (atom true) (neg (atom true))))

true-disjunction : disjunction ≡ true
true-disjunction = refl

false-conjunction : conjunction ≡ false
false-conjunction = refl
