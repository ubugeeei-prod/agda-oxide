{-# OPTIONS --cubical #-}
module algebraic_topology where

open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Builtin.Cubical.Glue using (isEquiv; equiv-proof; _≃_; primGlue) renaming (prim^unglue to unglue)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Int using (Int; pos; negsuc)

-- The fundamental group of the circle. S¹ is a point with a loop; its loop
-- space ΩS¹ = (base ≡ base) carries a winding number, computed by
-- transporting along the universal cover, a family of copies of ℤ glued by
-- univalence. The encode–decode method proves that winding numbers and
-- loopⁿ are inverse bijections: every loop is loopⁿ for exactly one
-- integer n. With the iso-to-equivalence lemma this is the equivalence
-- ΩS¹ ≃ ℤ, and by univalence the path of types ΩS¹ ≡ ℤ. A last section
-- shows that the torus is the product of two circles.

------------------------------------------------------------------------
-- Paths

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

------------------------------------------------------------------------
-- The integers, with successor and predecessor inverse to each other.
sucℤ predℤ : Int → Int
sucℤ (pos n)          = pos (suc n)
sucℤ (negsuc zero)    = pos zero
sucℤ (negsuc (suc n)) = negsuc n
predℤ (pos zero)    = negsuc zero
predℤ (pos (suc n)) = pos n
predℤ (negsuc n)    = negsuc (suc n)

predSuc : (z : Int) → predℤ (sucℤ z) ≡ z
predSuc (pos n)          = refl
predSuc (negsuc zero)    = refl
predSuc (negsuc (suc n)) = refl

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

------------------------------------------------------------------------
-- Univalence for this equivalence: Glue builds a path of types along it.
idEquiv : (A : Set) → A ≃ A
idEquiv A = (λ a → a) , record { equiv-proof = λ a → (a , refl) , λ z i → snd z (~ i) , λ j → snd z (~ i ∨ j) }

ua : {A B : Set} → A ≃ B → A ≡ B
ua {A} {B} e i = primGlue B (λ { (i = i0) → A ; (i = i1) → B })
                            (λ { (i = i0) → e ; (i = i1) → idEquiv B })

------------------------------------------------------------------------
-- The circle and its universal cover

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

------------------------------------------------------------------------
-- Winding numbers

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

------------------------------------------------------------------------
-- Encode–decode: every loop is loopⁿ for its winding number

-- Over the loop, loopⁿ⁻¹ turns into loopⁿ: a square whose top edge runs
-- along loop.
decodeSquare : (n : Int) → PathP (λ i → base ≡ loop i) (loop^ (predℤ n)) (loop^ n)
decodeSquare (pos zero)    i j = loop (i ∨ ~ j)
decodeSquare (pos (suc n)) i j =
  hcomp (λ k → λ { (i = i0) → loop^ (pos n) j ; (j = i0) → base ; (j = i1) → loop (i ∧ k) })
        (loop^ (pos n) j)
decodeSquare (negsuc n)    i j =
  hcomp (λ k → λ { (i = i1) → loop^ (negsuc n) j ; (j = i0) → base ; (j = i1) → loop (i ∨ ~ k) })
        (loop^ (negsuc n) j)

-- Decoding a point of the cover over x gives a path from base to x. Over
-- the loop, an element y of the glued fibre unglues to an integer; the
-- square above, corrected by predSuc at the start, gives the path.
decode : (x : S¹) → helix x → base ≡ x
decode base         = loop^
decode (loop i) y j =
  hcomp (λ k → λ { (i = i0) → loop^ (predSuc y k) j
                 ; (i = i1) → loop^ y j
                 ; (j = i0) → base
                 ; (j = i1) → loop i })
        (decodeSquare (unglue {φ = i ∨ ~ i} y) i j)

encode : (x : S¹) → base ≡ x → helix x
encode x p = transport (λ i → helix (p i)) (pos zero)

-- Decoding after encoding is the identity, by path induction: for refl
-- both sides compute to refl.
decode-encode : (x : S¹) (p : base ≡ x) → decode x (encode x p) ≡ p
decode-encode x p = J′ (λ x p → decode x (encode x p) ≡ p) refl p
  where
    J′ : {x : S¹} (P : (y : S¹) → x ≡ y → Set) → P x refl → {y : S¹} (p : x ≡ y) → P y p
    J′ P d p = transport (λ i → P (p i) (λ j → p (i ∧ j))) d

-- The two maps are inverse: ΩS¹ ≅ ℤ.
record Iso (A B : Set) : Set where
  field
    to      : A → B
    from    : B → A
    to-from : (b : B) → to (from b) ≡ b
    from-to : (a : A) → from (to a) ≡ a

ΩS¹≅ℤ : Iso ΩS¹ Int
ΩS¹≅ℤ = record { to = winding ; from = loop^ ; to-from = winding-loop^
               ; from-to = decode-encode base }

-- A bijection with inverse proofs is an equivalence: every fibre is
-- contractible. Given two points (x0 , p0) and (x1 , p1) of the fibre over
-- y, the squares below build a path between them from the round trips.
-- (This is the iso-to-equivalence lemma of the Cubical library.)
iso→equiv : {A B : Set} → Iso A B → A ≃ B
iso→equiv {A} {B} i = f , record { equiv-proof = λ y → (g y , s y) , λ z → lemma y (g y) (fst′ z) (s y) (snd z) }
  where
    open Iso i renaming (to to f; from to g; to-from to s; from-to to t)
    fst′ : {y : B} → Σ A (λ x → f x ≡ y) → A
    fst′ (x , _) = x
    lemma : (y : B) (x0 x1 : A) (p0 : f x0 ≡ y) (p1 : f x1 ≡ y) → (x0 , p0) ≡ (x1 , p1)
    lemma y x0 x1 p0 p1 = λ i → p i , λ j → sq1 i (~ j)
      where
        fill0 fill1 : I → I → A
        fill0 i l = hcomp (λ k → λ { (i = i1) → t x0 (l ∧ k) ; (i = i0) → g y ; (l = i0) → g (p0 (~ i)) })
                          (g (p0 (~ i)))
        fill1 i l = hcomp (λ k → λ { (i = i1) → t x1 (l ∧ k) ; (i = i0) → g y ; (l = i0) → g (p1 (~ i)) })
                          (g (p1 (~ i)))
        fill2 : I → I → A
        fill2 i l = hcomp (λ k → λ { (i = i1) → fill1 (l ∧ k) i1 ; (i = i0) → fill0 (l ∧ k) i1 ; (l = i0) → g y })
                          (g y)
        p : x0 ≡ x1
        p i = fill2 i i1
        sq : I → I → A
        sq i j = hcomp (λ k → λ { (i = i1) → fill1 j (~ k)
                                ; (i = i0) → fill0 j (~ k)
                                ; (j = i1) → t (fill2 i i1) (~ k)
                                ; (j = i0) → g y })
                       (fill2 i j)
        sq1 : I → I → B
        sq1 i j = hcomp (λ k → λ { (i = i1) → s (p1 (~ j)) k
                                 ; (i = i0) → s (p0 (~ j)) k
                                 ; (j = i1) → s (f (p i)) k
                                 ; (j = i0) → s y k })
                        (f (sq i j))

-- The fundamental group of the circle is ℤ: as an equivalence, and by
-- univalence as a path of types.
ΩS¹≃ℤ : ΩS¹ ≃ Int
ΩS¹≃ℤ = iso→equiv ΩS¹≅ℤ

ΩS¹≡ℤ : ΩS¹ ≡ Int
ΩS¹≡ℤ = ua ΩS¹≃ℤ

-- Every loop is a power of loop.
every-loop : (p : ΩS¹) → loop^ (winding p) ≡ p
every-loop = decode-encode base

------------------------------------------------------------------------
-- The torus is the product of two circles

data Torus : Set where
  point  : Torus
  line₁  : point ≡ point
  line₂  : point ≡ point
  square : PathP (λ i → line₁ i ≡ line₁ i) line₂ line₂

record _×_ (A B : Set) : Set where
  constructor _,,_
  field
    first  : A
    second : B

torus→circles : Torus → S¹ × S¹
torus→circles point        = base ,, base
torus→circles (line₁ i)    = loop i ,, base
torus→circles (line₂ j)    = base ,, loop j
torus→circles (square i j) = loop i ,, loop j

circles→torus : S¹ × S¹ → Torus
circles→torus (base   ,, base)   = point
circles→torus (loop i ,, base)   = line₁ i
circles→torus (base   ,, loop j) = line₂ j
circles→torus (loop i ,, loop j) = square i j

torus≅circles : Iso Torus (S¹ × S¹)
torus≅circles = record
  { to      = torus→circles
  ; from    = circles→torus
  ; to-from = λ { (base ,, base) → refl ; (loop _ ,, base) → refl
                ; (base ,, loop _) → refl ; (loop _ ,, loop _) → refl }
  ; from-to = λ { point → refl ; (line₁ _) → refl ; (line₂ _) → refl ; (square _ _) → refl }
  }
