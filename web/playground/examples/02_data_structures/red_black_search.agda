module red_black_search where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- How can a search forget half the tree without overlooking a key?
-- A membership witness gives a path to the key. The bounds at each
-- node rule out any path that would contradict the comparison.
--
-- This is the search operation from red_black_trees. Prove that a
-- successful search produces a witness and that every witness forces
-- the search to succeed, independently of insertion and deletion.

------------------------------------------------------------------------
-- Strict order on keys and bounds

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 4 _<_ _<ᴮ_ _∈_

data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

<-trans : ∀ {m n p} → m < n → n < p → m < p
<-trans z<s     (s<s _) = z<s
<-trans (s<s p) (s<s q) = s<s (<-trans p q)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s<s p) = <-irrefl p

-- Trichotomy, with evidence.
data Tri (m n : Nat) : Set where
  lt : m < n → Tri m n
  eq : m ≡ n → Tri m n
  gt : n < m → Tri m n

tri : ∀ m n → Tri m n
tri zero    zero    = eq refl
tri zero    (suc n) = lt z<s
tri (suc m) zero    = gt z<s
tri (suc m) (suc n) with tri m n
... | lt p    = lt (s<s p)
... | eq refl = eq refl
... | gt p    = gt (s<s p)

-- Keys extended with bounds below and above every natural number.
data Bound : Set where
  -∞ +∞ : Bound
  #_    : Nat → Bound

infix 9 #_

data _<ᴮ_ : Bound → Bound → Set where
  -∞<+∞ : -∞ <ᴮ +∞
  -∞<#  : ∀ {n} → -∞ <ᴮ # n
  #<+∞  : ∀ {n} → # n <ᴮ +∞
  #<#   : ∀ {m n} → m < n → # m <ᴮ # n

<ᴮ-trans : ∀ {a b c} → a <ᴮ b → b <ᴮ c → a <ᴮ c
<ᴮ-trans -∞<#    #<+∞    = -∞<+∞
<ᴮ-trans -∞<#    (#<# _) = -∞<#
<ᴮ-trans (#<# _) #<+∞    = #<+∞
<ᴮ-trans (#<# p) (#<# q) = #<# (<-trans p q)

------------------------------------------------------------------------
-- Trees

data Colour : Set where
  red black : Colour

-- RB l u c n: keys strictly between l and u, root colour c, black height
-- n. A leaf carries the proof l < u, so each key lies strictly between
-- its neighbours in the tree.
data RB (l u : Bound) : Colour → Nat → Set where
  leaf  : l <ᴮ u → RB l u black zero
  red   : ∀ {n} (x : Nat) → RB l (# x) black n → RB (# x) u black n → RB l u red n
  black : ∀ {c d n} (x : Nat) → RB l (# x) c n → RB (# x) u d n → RB l u black (suc n)

------------------------------------------------------------------------
-- Membership, decided by search

data _∈_ (x : Nat) : ∀ {l u c n} → RB l u c n → Set where
  red-here    : ∀ {l u n} {a : RB l (# x) black n} {b : RB (# x) u black n} → x ∈ red x a b
  red-left    : ∀ {l u n y} {a : RB l (# y) black n} {b : RB (# y) u black n} → x ∈ a → x ∈ red y a b
  red-right   : ∀ {l u n y} {a : RB l (# y) black n} {b : RB (# y) u black n} → x ∈ b → x ∈ red y a b
  black-here  : ∀ {l u c d n} {a : RB l (# x) c n} {b : RB (# x) u d n} → x ∈ black x a b
  black-left  : ∀ {l u c d n y} {a : RB l (# y) c n} {b : RB (# y) u d n} → x ∈ a → x ∈ black y a b
  black-right : ∀ {l u c d n y} {a : RB l (# y) c n} {b : RB (# y) u d n} → x ∈ b → x ∈ black y a b

member : ∀ {l u c n} → Nat → RB l u c n → Bool
member x (leaf _) = false
member x (red y a b) with tri x y
... | lt _ = member x a
... | eq _ = true
... | gt _ = member x b
member x (black y a b) with tri x y
... | lt _ = member x a
... | eq _ = true
... | gt _ = member x b

-- The bounds of a tree hold between its extremes, and around every member.
bounds : ∀ {l u c n} → RB l u c n → l <ᴮ u
bounds (leaf p)      = p
bounds (red x a b)   = <ᴮ-trans (bounds a) (bounds b)
bounds (black x a b) = <ᴮ-trans (bounds a) (bounds b)

lower : ∀ {x l u c n} {t : RB l u c n} → x ∈ t → l <ᴮ # x
lower (red-here {a = a})      = bounds a
lower (red-left m)            = lower m
lower (red-right {a = a} m)   = <ᴮ-trans (bounds a) (lower m)
lower (black-here {a = a})    = bounds a
lower (black-left m)          = lower m
lower (black-right {a = a} m) = <ᴮ-trans (bounds a) (lower m)

upper : ∀ {x l u c n} {t : RB l u c n} → x ∈ t → # x <ᴮ u
upper (red-here {b = b})     = bounds b
upper (red-left {b = b} m)   = <ᴮ-trans (upper m) (bounds b)
upper (red-right m)          = upper m
upper (black-here {b = b})   = bounds b
upper (black-left {b = b} m) = <ᴮ-trans (upper m) (bounds b)
upper (black-right m)        = upper m

below : ∀ {x y} → # x <ᴮ # y → x < y
below (#<# p) = p

member-sound : ∀ {x l u c n} (t : RB l u c n) → member x t ≡ true → x ∈ t
member-sound (leaf _) ()
member-sound {x} (red y a b) p with tri x y
... | lt _    = red-left (member-sound a p)
... | eq refl = red-here
... | gt _    = red-right (member-sound b p)
member-sound {x} (black y a b) p with tri x y
... | lt _    = black-left (member-sound a p)
... | eq refl = black-here
... | gt _    = black-right (member-sound b p)

-- Completeness uses the order: a key below y is never right of y.
member-complete : ∀ {x l u c n} {t : RB l u c n} → x ∈ t → member x t ≡ true
member-complete {x} red-here with tri x x
... | lt x<x = ⊥-elim (<-irrefl x<x)
... | eq _   = refl
... | gt x<x = ⊥-elim (<-irrefl x<x)
member-complete {x} (red-left {y = y} m) with tri x y
... | lt _   = member-complete m
... | eq _   = refl
... | gt y<x = ⊥-elim (<-irrefl (<-trans y<x (below (upper m))))
member-complete {x} (red-right {y = y} m) with tri x y
... | lt x<y = ⊥-elim (<-irrefl (<-trans x<y (below (lower m))))
... | eq _   = refl
... | gt _   = member-complete m
member-complete {x} black-here with tri x x
... | lt x<x = ⊥-elim (<-irrefl x<x)
... | eq _   = refl
... | gt x<x = ⊥-elim (<-irrefl x<x)
member-complete {x} (black-left {y = y} m) with tri x y
... | lt _   = member-complete m
... | eq _   = refl
... | gt y<x = ⊥-elim (<-irrefl (<-trans y<x (below (upper m))))
member-complete {x} (black-right {y = y} m) with tri x y
... | lt x<y = ⊥-elim (<-irrefl (<-trans x<y (below (lower m))))
... | eq _   = refl
... | gt _   = member-complete m

------------------------------------------------------------------------
-- One black root and two red children. The bounds in the leaves
-- certify the strict inequalities between adjacent keys.

sample : RB -∞ +∞ black 1
sample = black 2
  (red 1 (leaf -∞<#) (leaf (#<# (s<s z<s))))
  (red 3 (leaf (#<# (s<s (s<s z<s)))) (leaf #<+∞))

queries : List Bool
queries = member 1 sample ∷ member 2 sample ∷ member 3 sample ∷ member 4 sample ∷ []

found : 3 ∈ sample
found = member-sound sample refl

left-path : 1 ∈ sample
left-path = black-left red-here

left-hit : member 1 sample ≡ true
left-hit = member-complete left-path

outside : member 4 sample ≡ false
outside = refl
