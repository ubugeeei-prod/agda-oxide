module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-trans : ∀ {m n p} → m ≤ n → n ≤ p → m ≤ p
≤-trans z≤n       _         = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- Nothing is strictly below itself.
<-irrefl : ∀ {n} → suc n ≤ n → ⊥
<-irrefl (s≤s p) = <-irrefl p

≤-step : ∀ {m n} → suc m ≤ n → m ≤ n
≤-step (s≤s z≤n)       = z≤n
≤-step (s≤s (s≤s p)) = s≤s (≤-step (s≤s p))

-- Trichotomy, with evidence.
data Tri (m n : Nat) : Set where
  lt : suc m ≤ n → Tri m n
  eq : m ≡ n     → Tri m n
  gt : suc n ≤ m → Tri m n

tri : ∀ m n → Tri m n
tri zero    zero    = eq refl
tri zero    (suc n) = lt (s≤s z≤n)
tri (suc m) zero    = gt (s≤s z≤n)
tri (suc m) (suc n) with tri m n
... | lt p    = lt (s≤s p)
... | eq refl = eq refl
... | gt p    = gt (s≤s p)

-- Keys extended with bounds below and above every natural number.
data Bound : Set where
  -∞ +∞ : Bound
  #_    : Nat → Bound

infix 9 #_
infix 4 _≤_ _≤ᴮ_ _∈_

data _≤ᴮ_ : Bound → Bound → Set where
  -∞≤ : ∀ {b} → -∞ ≤ᴮ b
  ≤+∞ : ∀ {b} → b ≤ᴮ +∞
  #≤# : ∀ {m n} → m ≤ n → # m ≤ᴮ # n

≤ᴮ-trans : ∀ {a b c} → a ≤ᴮ b → b ≤ᴮ c → a ≤ᴮ c
≤ᴮ-trans -∞≤     _       = -∞≤
≤ᴮ-trans _       ≤+∞     = ≤+∞
≤ᴮ-trans (#≤# p) (#≤# q) = #≤# (≤-trans p q)

-- A search tree whose keys all lie between l and u. The left subtree is
-- bounded above by the key, and the right subtree below by it, so an
-- unordered tree cannot be built.
data BST (l u : Bound) : Set where
  leaf : l ≤ᴮ u → BST l u
  node : (x : Nat) → BST l (# x) → BST (# x) u → BST l u

bounds : ∀ {l u} → BST l u → l ≤ᴮ u
bounds (leaf p)     = p
bounds (node x s t) = ≤ᴮ-trans (bounds s) (bounds t)

-- Insertion keeps the invariant by construction. Duplicates are ignored.
insert : ∀ {l u} (x : Nat) → l ≤ᴮ # x → # x ≤ᴮ u → BST l u → BST l u
insert x lx xu (leaf _) = node x (leaf lx) (leaf xu)
insert x lx xu (node y s t) with tri x y
... | lt x<y = node y (insert x lx (#≤# (≤-step x<y)) s) t
... | eq _   = node y s t
... | gt y<x = node y s (insert x (#≤# (≤-step y<x)) xu t)

Tree : Set
Tree = BST -∞ +∞

fromList : List Nat → Tree
fromList []       = leaf -∞≤
fromList (x ∷ xs) = insert x -∞≤ ≤+∞ (fromList xs)

member : ∀ {l u} → Nat → BST l u → Bool
member x (leaf _) = false
member x (node y s t) with tri x y
... | lt _ = member x s
... | eq _ = true
... | gt _ = member x t

data _∈_ (x : Nat) : ∀ {l u} → BST l u → Set where
  here  : ∀ {l u} {s : BST l (# x)} {t : BST (# x) u} → x ∈ node x s t
  left  : ∀ {l u y} {s : BST l (# y)} {t : BST (# y) u} → x ∈ s → x ∈ node y s t
  right : ∀ {l u y} {s : BST l (# y)} {t : BST (# y) u} → x ∈ t → x ∈ node y s t

-- Every member respects the bounds of its tree.
lower : ∀ {x l u} {t : BST l u} → x ∈ t → l ≤ᴮ # x
lower (here {s = s})    = bounds s
lower (left m)          = lower m
lower (right {s = s} m) = ≤ᴮ-trans (bounds s) (lower m)

upper : ∀ {x l u} {t : BST l u} → x ∈ t → # x ≤ᴮ u
upper (here {t = t})   = bounds t
upper (left {t = t} m) = ≤ᴮ-trans (upper m) (bounds t)
upper (right m)        = upper m

unwrap : ∀ {m n} → # m ≤ᴮ # n → m ≤ n
unwrap (#≤# p) = p

-- The search answers true exactly for members.
member-sound : ∀ {x l u} (t : BST l u) → member x t ≡ true → x ∈ t
member-sound (leaf _) ()
member-sound {x} (node y s t) p with tri x y
... | lt _    = left (member-sound s p)
... | eq refl = here
... | gt _    = right (member-sound t p)

-- Completeness uses the ordering: a key below y cannot sit right of y.
member-complete : ∀ {x l u} {t : BST l u} → x ∈ t → member x t ≡ true
member-complete {x} here with tri x x
... | lt x<x = ⊥-elim (<-irrefl x<x)
... | eq _   = refl
... | gt x<x = ⊥-elim (<-irrefl x<x)
member-complete {x} (left {y = y} m) with tri x y
... | lt _   = member-complete m
... | eq _   = refl
... | gt y<x = ⊥-elim (<-irrefl (≤-trans y<x (unwrap (upper m))))
member-complete {x} (right {y = y} m) with tri x y
... | lt x<y = ⊥-elim (<-irrefl (≤-trans x<y (unwrap (lower m))))
... | eq _   = refl
... | gt _   = member-complete m

example : Tree
example = fromList (5 ∷ 2 ∷ 8 ∷ 1 ∷ 9 ∷ 3 ∷ [])

finds : member 8 example ≡ true
finds = refl

misses : member 4 example ≡ false
misses = refl
