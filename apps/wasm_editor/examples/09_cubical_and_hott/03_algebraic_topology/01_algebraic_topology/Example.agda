{-# OPTIONS --cubical #-}
module Example where

open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Cubical.Glue using (isEquiv; equiv-proof; _≃_; primGlue)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Int using (Int; pos; negsuc)

-- The circle S¹ is a point with a loop. Its loop space ΩS¹ = (base ≡ base)
-- carries a winding number, computed by transporting along the universal
-- cover. We prove winding (loopⁿ) ≡ n for every integer n, so ℤ is a retract
-- of ΩS¹, and that loop is not trivial. The other half of ΩS¹ ≃ ℤ,
-- loopⁿ of the winding number of p is p (encode–decode), is not proved here.

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (~ i)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)

_∙_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i = hcomp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)

infixl 30 _∙_

transport : {A B : Set} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

-- The integers, with successor and predecessor inverse to each other.
sucℤ predℤ : Int → Int
sucℤ (pos n)          = pos (suc n)
sucℤ (negsuc zero)    = pos zero
sucℤ (negsuc (suc n)) = negsuc n
predℤ (pos zero)    = negsuc zero
predℤ (pos (suc n)) = pos n
predℤ (negsuc n)    = negsuc (suc n)

sucPred : (z : Int) → sucℤ (predℤ z) ≡ z
sucPred (pos zero)    = refl
sucPred (pos (suc n)) = refl
sucPred (negsuc n)    = refl

-- Path induction from transport, used to contract the fibres of sucℤ.
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl → {y : A} (p : x ≡ y) → P y p
J P d p = transport (λ i → P (p i) (λ j → p (i ∧ j))) d

-- Every fibre of sucℤ is contractible, with centre (predℤ y , sucPred y).
fibre : (x : Int) {y : Int} (p : sucℤ x ≡ y) → (predℤ y , sucPred y) ≡ (x , p)
fibre x = J (λ y p → (predℤ y , sucPred y) ≡ (x , p)) (centre x)
  where
  centre : (x : Int) → (predℤ (sucℤ x) , sucPred (sucℤ x)) ≡ (x , refl)
  centre (pos n)          = refl
  centre (negsuc zero)    = refl
  centre (negsuc (suc n)) = refl

sucEquiv : Int ≃ Int
sucEquiv = sucℤ , record { equiv-proof = λ y → (predℤ y , sucPred y) , λ { (x , p) → fibre x p } }

-- Univalence for this equivalence: Glue builds a path of types along it.
idEquiv : (A : Set) → A ≃ A
idEquiv A = (λ a → a) , record { equiv-proof = λ a → (a , refl) , λ z i → snd z (~ i) , λ j → snd z (~ i ∨ j) }

ua : {A B : Set} → A ≃ B → A ≡ B
ua {A} {B} e i = primGlue B (λ { (i = i0) → A ; (i = i1) → B })
                            (λ { (i = i0) → e ; (i = i1) → idEquiv B })

data S¹ : Set where
  base : S¹
  loop : base ≡ base

ΩS¹ : Set
ΩS¹ = base ≡ base

-- The universal cover: the fibre over base is ℤ, and going once around
-- the loop shifts it by one.
helix : S¹ → Set
helix base     = Int
helix (loop i) = ua sucEquiv i

winding : ΩS¹ → Int
winding p = transport (λ i → helix (p i)) (pos zero)

-- Loops built from integers: loopⁿ.
loop^ : Int → ΩS¹
loop^ (pos zero)       = refl
loop^ (pos (suc n))    = loop^ (pos n) ∙ loop
loop^ (negsuc zero)    = sym loop
loop^ (negsuc (suc n)) = loop^ (negsuc n) ∙ sym loop

-- The winding number computes on concrete loops.
once : winding loop ≡ pos 1
once = refl

twice : winding (loop ∙ loop) ≡ pos 2
twice = refl

backwards : winding (sym loop ∙ sym loop ∙ sym loop) ≡ negsuc 2
backwards = refl

round-trip : winding (loop^ (pos 3)) ≡ pos 3
round-trip = refl

-- In general, winding (p ∙ loop) computes to sucℤ (winding p), so the winding
-- number of loopⁿ is n for every integer n.
winding-loop^ : (n : Int) → winding (loop^ n) ≡ n
winding-loop^ (pos zero)       = refl
winding-loop^ (pos (suc n))    = cong sucℤ (winding-loop^ (pos n))
winding-loop^ (negsuc zero)    = refl
winding-loop^ (negsuc (suc n)) = cong predℤ (winding-loop^ (negsuc n))

-- Hence the circle is not simply connected: loop is not the constant loop.
data ⊥ : Set where

loop≢refl : loop ≡ refl → ⊥
loop≢refl p = transport (λ i → code (winding (p i))) zero
  where
  code : Int → Set
  code (pos (suc _)) = Nat
  code _             = ⊥
