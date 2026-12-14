{-# OPTIONS --cubical #-}
module Example where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)

-- In Cubical Agda a path x ≡ y is a function from the interval I whose
-- value at i0 is x and at i1 is y. Many laws then hold by computation.

variable
  ℓ : Level
  A B : Set ℓ
  x y z : A

refl : x ≡ x
refl {x = x} = λ _ → x

sym : x ≡ y → y ≡ x
sym p i = p (~ i)

cong : (f : A → B) → x ≡ y → f x ≡ f y
cong f p i = f (p i)

-- Reversing twice and mapping a composite are definitional.
sym-sym : (p : x ≡ y) → sym (sym p) ≡ p
sym-sym p = refl

cong-∘ : {C : Set} (f : A → B) (g : B → C) (p : x ≡ y)
       → cong g (cong f p) ≡ cong (λ a → g (f a)) p
cong-∘ f g p = refl

-- Function extensionality is a one-liner: swap the two arguments.
funExt : {f g : A → B} → ((a : A) → f a ≡ g a) → f ≡ g
funExt h i a = h a i

not : Bool → Bool
not true  = false
not false = true

not-not : (b : Bool) → not (not b) ≡ b
not-not true  = refl
not-not false = refl

involution : (λ b → not (not b)) ≡ (λ b → b)
involution = funExt not-not

-- Connections. The square p (i ∧ j) contracts every based path to refl,
-- so the type of paths out of a point is contractible.
isContr : Set ℓ → Set ℓ
isContr A = Σ A (λ c → (a : A) → c ≡ a)

singleton-contr : (a : A) → isContr (Σ A (λ b → a ≡ b))
singleton-contr a = (a , refl) , λ { (b , p) i → p i , λ j → p (i ∧ j) }

-- Transport is a primitive. J, path induction, follows from it.
transport : A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

transport-refl : (a : A) → transport refl a ≡ a
transport-refl {A = A} a i = transp (λ _ → A) i a

J : (P : (y : A) → x ≡ y → Set ℓ) → P x refl → (p : x ≡ y) → P y p
J P d p = transport (λ i → P (p i) (λ j → p (i ∧ j))) d

subst : (P : A → Set ℓ) → x ≡ y → P x → P y
subst P p = transport (cong P p)

-- Composition of paths fills a square with hcomp: its lid is the composite.
_∙_ : x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i = hcomp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)

infixr 30 _∙_

-- The trivial lid: composing with refl gives back p, up to a path that
-- has the original p as one side of its square.
∙-refl : (p : x ≡ y) → p ≡ p ∙ refl
∙-refl {x = x} {y = y} p j i =
  hcomp (λ k → λ { (i = i0) → x ; (i = i1) → y ; (j = i0) → p i }) (p i)

-- The interval as a higher inductive type: two points and a path.
data Interval : Set where
  zero one : Interval
  seg      : zero ≡ one

Interval-contr : isContr Interval
Interval-contr = zero , λ { zero → refl ; one → seg ; (seg i) j → seg (i ∧ j) }

-- The interval type alone yields function extensionality again.
module _ {f g : A → B} (h : (a : A) → f a ≡ g a) where
  along : A → Interval → B
  along a zero    = f a
  along a one     = g a
  along a (seg i) = h a i

  funExt′ : f ≡ g
  funExt′ i a = along a (seg i)

-- Transport in a constant family computes away.
five : transport (λ _ → Nat) 5 ≡ 5
five = refl
