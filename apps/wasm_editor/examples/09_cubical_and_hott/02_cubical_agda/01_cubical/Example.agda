{-# OPTIONS --cubical #-}
module Example where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Cubical.Glue using (isEquiv; equiv-proof; _≃_; primGlue)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)

-- In Cubical Agda a path x ≡ y is a function from the interval I whose
-- value at i0 is x and at i1 is y. Many laws then hold by computation.
--
-- Sections: paths and their basic operations; function extensionality;
-- contractible singletons; transport and path induction; composition with
-- hcomp and the groupoid laws; univalence with Glue types, giving a second
-- path Bool ≡ Bool; higher inductive types (the interval and the
-- propositional truncation).

------------------------------------------------------------------------
-- Paths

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

------------------------------------------------------------------------
-- Function extensionality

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

------------------------------------------------------------------------
-- Contractible singletons

-- Connections. The square p (i ∧ j) contracts every based path to refl,
-- so the type of paths out of a point is contractible.
isContr : Set ℓ → Set ℓ
isContr A = Σ A (λ c → (a : A) → c ≡ a)

singleton-contr : (a : A) → isContr (Σ A (λ b → a ≡ b))
singleton-contr a = (a , refl) , λ { (b , p) i → p i , λ j → p (i ∧ j) }

------------------------------------------------------------------------
-- Transport and path induction

-- Transport is a primitive. J, path induction, follows from it.
transport : A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

transport-refl : (a : A) → transport refl a ≡ a
transport-refl {A = A} a i = transp (λ _ → A) i a

J : (P : (y : A) → x ≡ y → Set ℓ) → P x refl → (p : x ≡ y) → P y p
J P d p = transport (λ i → P (p i) (λ j → p (i ∧ j))) d

subst : (P : A → Set ℓ) → x ≡ y → P x → P y
subst P p = transport (cong P p)

-- J computes on refl up to a path, given by transport-refl.
J-refl : (P : (y : A) → x ≡ y → Set ℓ) (d : P x refl) → J P d refl ≡ d
J-refl P d = transport-refl d

------------------------------------------------------------------------
-- Composition and the groupoid laws

-- Composition of paths fills a square with hcomp: its lid is the composite.
_∙_ : x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i = hcomp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)

infixr 30 _∙_

-- The trivial lid: composing with refl gives back p, up to a path that
-- has the original p as one side of its square.
∙-refl : (p : x ≡ y) → p ≡ p ∙ refl
∙-refl {x = x} {y = y} p j i =
  hcomp (λ k → λ { (i = i0) → x ; (i = i1) → y ; (j = i0) → p i }) (p i)

-- refl is also a left unit, by a square whose bottom face bends p.
refl-∙ : (p : x ≡ y) → p ≡ refl ∙ p
refl-∙ {x = x} p j i =
  hcomp (λ k → λ { (i = i0) → x ; (i = i1) → p k ; (j = i0) → p (i ∧ k) }) x

_■_ : {a b c : x ≡ y} → a ≡ b → b ≡ c → a ≡ c
_■_ = _∙_
infixr 30 _■_

-- Associativity and the inverse laws follow by path induction, from the
-- unit laws.
∙-assoc : (p : x ≡ y) (q : y ≡ z) {w : A} (r : z ≡ w) → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
∙-assoc p q r = J (λ _ r → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r))
                  (sym (∙-refl (p ∙ q)) ■ cong (p ∙_) (∙-refl q)) r

∙-sym : (p : x ≡ y) → p ∙ sym p ≡ refl
∙-sym p = J (λ _ p → p ∙ sym p ≡ refl) (sym (∙-refl refl)) p

sym-∙ : (p : x ≡ y) → sym p ∙ p ≡ refl
sym-∙ p = J (λ _ p → sym p ∙ p ≡ refl) (sym (∙-refl refl)) p

------------------------------------------------------------------------
-- Univalence: an equivalence gives a path between types

idEquiv : (A : Set) → A ≃ A
idEquiv A = (λ a → a) , record { equiv-proof = λ a →
  (a , refl) , λ z i → snd z (~ i) , λ j → snd z (~ i ∨ j) }

ua : {A B : Set} → A ≃ B → A ≡ B
ua {A} {B} e i = primGlue B (λ { (i = i0) → A ; (i = i1) → B })
                            (λ { (i = i0) → e ; (i = i1) → idEquiv B })

-- Negation is an equivalence: each fibre has centre (not y , not-not y),
-- and path induction on p : not x ≡ y contracts it.
not-equiv : Bool ≃ Bool
not-equiv = not , record { equiv-proof = λ y → (not y , not-not y) , λ { (x , p) → contract x p } }
  where
    centre : (x : Bool) → (not (not x) , not-not (not x)) ≡ (x , refl)
    centre true  = refl
    centre false = refl
    contract : (x : Bool) {y : Bool} (p : not x ≡ y) → (not y , not-not y) ≡ (x , p)
    contract x p = J (λ y p → (not y , not-not y) ≡ (x , p)) (centre x) p

-- Transporting along the path computes to the equivalence.
flip : Bool ≡ Bool
flip = ua not-equiv

flips : transport flip true ≡ false
flips = refl

-- So Bool ≡ Bool has a path other than refl.
data ⊥ : Set where

true≢false : true ≡ false → ⊥
true≢false p = transport (cong (λ { true → Bool ; false → ⊥ }) p) true

-- Transport along refl leaves true alone, while transport along flip
-- sends it to false; so flip and refl are different paths.
flip≢refl : flip ≡ refl → ⊥
flip≢refl q = true≢false (sym (cong (λ P → transport P true) q))

------------------------------------------------------------------------
-- Higher inductive types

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

-- The propositional truncation: any two elements are equal.
data ∥_∥ (A : Set) : Set where
  ∣_∣    : A → ∥ A ∥
  squash : (x y : ∥ A ∥) → x ≡ y

isProp : Set ℓ → Set ℓ
isProp A = (a b : A) → a ≡ b

-- Maps into a proposition factor through the truncation.
∥∥-rec : {P : Set} → isProp P → (A → P) → ∥ A ∥ → P
∥∥-rec Pprop f ∣ a ∣          = f a
∥∥-rec Pprop f (squash x y i) = Pprop (∥∥-rec Pprop f x) (∥∥-rec Pprop f y) i

∥∥-map : (A → B) → ∥ A ∥ → ∥ B ∥
∥∥-map f = ∥∥-rec squash (λ a → ∣ f a ∣)

-- Transport in a constant family computes away.
five : transport (λ _ → Nat) 5 ≡ 5
five = refl
