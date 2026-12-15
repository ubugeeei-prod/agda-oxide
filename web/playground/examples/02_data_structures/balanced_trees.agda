module balanced_trees where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- AVL trees indexed by the bounds of their keys and by their height, in
-- the style of the standard library's Data.Tree.AVL.Indexed. Every tree
-- is ordered and balanced by construction. Insertion and deletion are
-- proved to act on the in-order key list exactly as sorted-list insertion
-- and deletion do, and the search is proved sound and complete.

------------------------------------------------------------------------
-- Equality, logic, and the order on the naturals

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix  3 ¬_
infix  4 _≤_ _<_ _<ᴮ_ _∈_
infixr 5 _++_

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

<-trans : ∀ {m n p} → m < n → n < p → m < p
<-trans (s≤s z≤n)     (s≤s _) = s≤s z≤n
<-trans (s≤s (s≤s p)) (s≤s q) = s≤s (<-trans (s≤s p) q)

<-irrefl : ∀ {n} → ¬ n < n
<-irrefl (s≤s p) = <-irrefl p

data Tri (m n : Nat) : Set where
  lt : m < n → Tri m n
  eq : m ≡ n → Tri m n
  gt : n < m → Tri m n

tri : ∀ m n → Tri m n
tri zero    zero    = eq refl
tri zero    (suc n) = lt (s≤s z≤n)
tri (suc m) zero    = gt (s≤s z≤n)
tri (suc m) (suc n) with tri m n
... | lt p    = lt (s≤s p)
... | eq refl = eq refl
... | gt p    = gt (s≤s p)

------------------------------------------------------------------------
-- Bounds: the keys extended with -∞ and +∞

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
<ᴮ-trans -∞<+∞   ()
<ᴮ-trans -∞<#    #<+∞    = -∞<+∞
<ᴮ-trans -∞<#    (#<# _) = -∞<#
<ᴮ-trans #<+∞    ()
<ᴮ-trans (#<# _) #<+∞    = #<+∞
<ᴮ-trans (#<# p) (#<# q) = #<# (<-trans p q)

unwrap : ∀ {m n} → # m <ᴮ # n → m < n
unwrap (#<# p) = p

------------------------------------------------------------------------
-- Heights and balance

-- A change of height by zero or one.
data Two : Set where
  0# 1# : Two

_⊕_ : Two → Nat → Nat
0# ⊕ n = n
1# ⊕ n = suc n

-- The height after a deletion: one less, or unchanged.
pred[_⊕_] : Two → Nat → Nat
pred[ i ⊕ zero  ] = zero
pred[ i ⊕ suc n ] = i ⊕ n

-- l ∼ r ⊔ m: the heights l and r differ by at most one, and m is the
-- larger of them.
data _∼_⊔_ : Nat → Nat → Nat → Set where
  ∼+ : ∀ {n} → n     ∼ suc n ⊔ suc n
  ∼0 : ∀ {n} → n     ∼ n     ⊔ n
  ∼- : ∀ {n} → suc n ∼ n     ⊔ suc n

max∼ : ∀ {i j m} → i ∼ j ⊔ m → m ∼ i ⊔ m
max∼ ∼+ = ∼-
max∼ ∼0 = ∼0
max∼ ∼- = ∼0

∼max : ∀ {i j m} → i ∼ j ⊔ m → j ∼ m ⊔ m
∼max ∼+ = ∼0
∼max ∼0 = ∼0
∼max ∼- = ∼+

------------------------------------------------------------------------
-- The trees

data AVL (l u : Bound) : Nat → Set where
  leaf : l <ᴮ u → AVL l u 0
  node : ∀ {hˡ hʳ h} (k : Nat) → AVL l (# k) hˡ → AVL (# k) u hʳ →
         hˡ ∼ hʳ ⊔ h → AVL l u (suc h)

-- A tree whose height may have grown (or shrunk) by one.
Grown : Bound → Bound → Nat → Set
Grown l u h = Σ Two (λ i → AVL l u (i ⊕ h))

Shrunk : Bound → Bound → Nat → Set
Shrunk l u h = Σ Two (λ i → AVL l u pred[ i ⊕ h ])

castʳ : ∀ {l m u h} → AVL l m h → m <ᴮ u → AVL l u h
castʳ (leaf p)         q = leaf (<ᴮ-trans p q)
castʳ (node k a b bal) q = node k a (castʳ b q) bal

------------------------------------------------------------------------
-- Rebalancing after one side changed height

-- The left side grew.
joinˡ⁺ : ∀ {l u hˡ hʳ h} (k : Nat) → Grown l (# k) hˡ → AVL (# k) u hʳ →
         hˡ ∼ hʳ ⊔ h → Grown l u (suc h)
joinˡ⁺ k₂ (0# , t₁) t₃ bal = 0# , node k₂ t₁ t₃ bal
joinˡ⁺ k₂ (1# , t₁) t₃ ∼0  = 1# , node k₂ t₁ t₃ ∼-
joinˡ⁺ k₂ (1# , t₁) t₃ ∼+  = 0# , node k₂ t₁ t₃ ∼0
-- The left side is now two higher: rotate once, or twice.
joinˡ⁺ k₄ (1# , node k₂ t₁ t₃ ∼-) t₅ ∼- = 0# , node k₂ t₁ (node k₄ t₃ t₅ ∼0) ∼0
joinˡ⁺ k₄ (1# , node k₂ t₁ t₃ ∼0) t₅ ∼- = 1# , node k₂ t₁ (node k₄ t₃ t₅ ∼-) ∼+
joinˡ⁺ k₆ (1# , node k₂ t₁ (node k₄ t₃ t₅ bal) ∼+) t₇ ∼- =
  0# , node k₄ (node k₂ t₁ t₃ (max∼ bal)) (node k₆ t₅ t₇ (∼max bal)) ∼0

-- The right side grew.
joinʳ⁺ : ∀ {l u hˡ hʳ h} (k : Nat) → AVL l (# k) hˡ → Grown (# k) u hʳ →
         hˡ ∼ hʳ ⊔ h → Grown l u (suc h)
joinʳ⁺ k₂ t₁ (0# , t₃) bal = 0# , node k₂ t₁ t₃ bal
joinʳ⁺ k₂ t₁ (1# , t₃) ∼0  = 1# , node k₂ t₁ t₃ ∼+
joinʳ⁺ k₂ t₁ (1# , t₃) ∼-  = 0# , node k₂ t₁ t₃ ∼0
joinʳ⁺ k₂ t₁ (1# , node k₄ t₃ t₅ ∼+) ∼+ = 0# , node k₄ (node k₂ t₁ t₃ ∼0) t₅ ∼0
joinʳ⁺ k₂ t₁ (1# , node k₄ t₃ t₅ ∼0) ∼+ = 1# , node k₄ (node k₂ t₁ t₃ ∼+) t₅ ∼-
joinʳ⁺ k₂ t₁ (1# , node k₆ (node k₄ t₃ t₅ bal) t₇ ∼-) ∼+ =
  0# , node k₄ (node k₂ t₁ t₃ (max∼ bal)) (node k₆ t₅ t₇ (∼max bal)) ∼0

-- The left side shrank.
joinˡ⁻ : ∀ {l u} hˡ {hʳ h} (k : Nat) → Shrunk l (# k) hˡ → AVL (# k) u hʳ →
         hˡ ∼ hʳ ⊔ h → Grown l u h
joinˡ⁻ zero    k₂ (0# , t₁) t₃ bal = 1# , node k₂ t₁ t₃ bal
joinˡ⁻ zero    k₂ (1# , t₁) t₃ bal = 1# , node k₂ t₁ t₃ bal
joinˡ⁻ (suc _) k₂ (0# , t₁) t₃ ∼+  = joinʳ⁺ k₂ t₁ (1# , t₃) ∼+
joinˡ⁻ (suc _) k₂ (0# , t₁) t₃ ∼0  = 1# , node k₂ t₁ t₃ ∼+
joinˡ⁻ (suc _) k₂ (0# , t₁) t₃ ∼-  = 0# , node k₂ t₁ t₃ ∼0
joinˡ⁻ (suc _) k₂ (1# , t₁) t₃ bal = 1# , node k₂ t₁ t₃ bal

-- The right side shrank.
joinʳ⁻ : ∀ {l u hˡ} hʳ {h} (k : Nat) → AVL l (# k) hˡ → Shrunk (# k) u hʳ →
         hˡ ∼ hʳ ⊔ h → Grown l u h
joinʳ⁻ zero    k₂ t₁ (0# , t₃) bal = 1# , node k₂ t₁ t₃ bal
joinʳ⁻ zero    k₂ t₁ (1# , t₃) bal = 1# , node k₂ t₁ t₃ bal
joinʳ⁻ (suc _) k₂ t₁ (0# , t₃) ∼-  = joinˡ⁺ k₂ (1# , t₁) t₃ ∼-
joinʳ⁻ (suc _) k₂ t₁ (0# , t₃) ∼0  = 1# , node k₂ t₁ t₃ ∼-
joinʳ⁻ (suc _) k₂ t₁ (0# , t₃) ∼+  = 0# , node k₂ t₁ t₃ ∼0
joinʳ⁻ (suc _) k₂ t₁ (1# , t₃) bal = 1# , node k₂ t₁ t₃ bal

------------------------------------------------------------------------
-- Insertion, removal of the least key, joining, and deletion

insert : ∀ {l u h} (x : Nat) → l <ᴮ # x → # x <ᴮ u → AVL l u h → Grown l u h
insert x lx xu (leaf _) = 1# , node x (leaf lx) (leaf xu) ∼0
insert x lx xu (node k a b bal) with tri x k
... | lt x<k = joinˡ⁺ k (insert x lx (#<# x<k) a) b bal
... | eq _   = 0# , node k a b bal
... | gt k<x = joinʳ⁺ k a (insert x (#<# k<x) xu b) bal

-- The least key of a nonempty tree, and the rest of the tree.
record HeadTail (l u : Bound) (h : Nat) : Set where
  constructor headtail
  field
    key   : Nat
    below : l <ᴮ # key
    rest  : Grown (# key) u h

headTail : ∀ {l u h} → AVL l u (suc h) → HeadTail l u h
headTail (node k₁ (leaf l<k₁) t₂ ∼+) = headtail k₁ l<k₁ (0# , t₂)
headTail (node k₁ (leaf l<k₁) t₂ ∼0) = headtail k₁ l<k₁ (0# , t₂)
headTail (node k₃ (node k₁ t₀ t₂ b) t₄ bal) with headTail (node k₁ t₀ t₂ b)
... | headtail k l<k t = headtail k l<k (joinˡ⁻ _ k₃ t t₄ bal)

-- Two trees separated by a key, joined without it.
join : ∀ {l m u hˡ hʳ h} → AVL l (# m) hˡ → AVL (# m) u hʳ → hˡ ∼ hʳ ⊔ h → Grown l u h
join t₁ (leaf m<u) ∼0 = 0# , castʳ t₁ m<u
join t₁ (leaf m<u) ∼- = 0# , castʳ t₁ m<u
join t₁ (node k t₂ t₃ b) bal with headTail (node k t₂ t₃ b)
... | headtail k₂ m<k₂ t = joinʳ⁻ _ k₂ (castʳ t₁ m<k₂) t bal

delete : ∀ {l u h} (x : Nat) → AVL l u h → Shrunk l u h
delete x (leaf p) = 0# , leaf p
delete x (node k a b bal) with tri x k
... | lt _ = joinˡ⁻ _ k (delete x a) b bal
... | eq _ = join a b bal
... | gt _ = joinʳ⁻ _ k a (delete x b) bal

------------------------------------------------------------------------
-- Search

member : ∀ {l u h} → Nat → AVL l u h → Bool
member x (leaf _) = false
member x (node k a b _) with tri x k
... | lt _ = member x a
... | eq _ = true
... | gt _ = member x b

data _∈_ (x : Nat) {l u : Bound} : ∀ {h} → AVL l u h → Set where
  here  : ∀ {hˡ hʳ h a b} {bal : hˡ ∼ hʳ ⊔ h} → x ∈ node x a b bal
  left  : ∀ {hˡ hʳ h k a b} {bal : hˡ ∼ hʳ ⊔ h} → x ∈ a → x ∈ node k a b bal
  right : ∀ {hˡ hʳ h k a b} {bal : hˡ ∼ hʳ ⊔ h} → x ∈ b → x ∈ node k a b bal

bounds : ∀ {l u h} → AVL l u h → l <ᴮ u
bounds (leaf p)       = p
bounds (node k a b _) = <ᴮ-trans (bounds a) (bounds b)

lower : ∀ {x l u h} {t : AVL l u h} → x ∈ t → l <ᴮ # x
lower (here {a = a})    = bounds a
lower (left m)          = lower m
lower (right {a = a} m) = <ᴮ-trans (bounds a) (lower m)

upper : ∀ {x l u h} {t : AVL l u h} → x ∈ t → # x <ᴮ u
upper (here {b = b})   = bounds b
upper (left {b = b} m) = <ᴮ-trans (upper m) (bounds b)
upper (right m)        = upper m

member-sound : ∀ {x l u h} (t : AVL l u h) → member x t ≡ true → x ∈ t
member-sound (leaf _) ()
member-sound {x} (node k a b _) p with tri x k
... | lt _    = left (member-sound a p)
... | eq refl = here
... | gt _    = right (member-sound b p)

member-complete : ∀ {x l u h} {t : AVL l u h} → x ∈ t → member x t ≡ true
member-complete {x} here with tri x x
... | lt x<x = ⊥-elim (<-irrefl x<x)
... | eq _   = refl
... | gt x<x = ⊥-elim (<-irrefl x<x)
member-complete {x} (left {k = k} m) with tri x k
... | lt _   = member-complete m
... | eq _   = refl
... | gt k<x = ⊥-elim (<-irrefl (<-trans k<x (unwrap (upper m))))
member-complete {x} (right {k = k} m) with tri x k
... | lt x<k = ⊥-elim (<-irrefl (<-trans x<k (unwrap (lower m))))
... | eq _   = refl
... | gt _   = member-complete m

------------------------------------------------------------------------
-- The in-order key list is strictly increasing

_++_ : List Nat → List Nat → List Nat
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-[] : ∀ xs → xs ++ [] ≡ xs
++-[] []       = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

keys : ∀ {l u h} → AVL l u h → List Nat
keys (leaf _)       = []
keys (node k a b _) = keys a ++ (k ∷ keys b)

data Ordered (l : Bound) : List Nat → Bound → Set where
  nil  : ∀ {u} → l <ᴮ u → Ordered l [] u
  cons : ∀ {x xs u} → l <ᴮ # x → Ordered (# x) xs u → Ordered l (x ∷ xs) u

splice : ∀ {l k u xs ys} → Ordered l xs (# k) → Ordered (# k) ys u →
         Ordered l (xs ++ (k ∷ ys)) u
splice (nil p)    q = cons p q
splice (cons p o) q = cons p (splice o q)

keys-ordered : ∀ {l u h} (t : AVL l u h) → Ordered l (keys t) u
keys-ordered (leaf p)       = nil p
keys-ordered (node k a b _) = splice (keys-ordered a) (keys-ordered b)

widen : ∀ {l m u xs} → Ordered l xs m → m <ᴮ u → Ordered l xs u
widen (nil p)    q = nil (<ᴮ-trans p q)
widen (cons p o) q = cons p (widen o q)

ordered-bound : ∀ {l u xs} → Ordered l xs u → l <ᴮ u
ordered-bound (nil p)    = p
ordered-bound (cons p o) = <ᴮ-trans p (ordered-bound o)

------------------------------------------------------------------------
-- Rebalancing keeps the in-order key list

rot₁ : ∀ f₁ k₂ f₃ k₄ f₅ → f₁ ++ k₂ ∷ (f₃ ++ k₄ ∷ f₅) ≡ (f₁ ++ k₂ ∷ f₃) ++ k₄ ∷ f₅
rot₁ f₁ k₂ f₃ k₄ f₅ = sym (++-assoc f₁ (k₂ ∷ f₃) (k₄ ∷ f₅))

rot₂ : ∀ f₁ k₂ f₃ k₄ f₅ k₆ f₇ →
       (f₁ ++ k₂ ∷ f₃) ++ k₄ ∷ (f₅ ++ k₆ ∷ f₇) ≡ f₁ ++ k₂ ∷ ((f₃ ++ k₄ ∷ f₅) ++ k₆ ∷ f₇)
rot₂ f₁ k₂ f₃ k₄ f₅ k₆ f₇ =
  trans (++-assoc f₁ (k₂ ∷ f₃) (k₄ ∷ (f₅ ++ k₆ ∷ f₇)))
        (cong (λ z → f₁ ++ k₂ ∷ z) (sym (++-assoc f₃ (k₄ ∷ f₅) (k₆ ∷ f₇))))

keys-castʳ : ∀ {l m u h} (t : AVL l m h) (q : m <ᴮ u) → keys (castʳ t q) ≡ keys t
keys-castʳ (leaf _)       q = refl
keys-castʳ (node k a b _) q = cong (λ z → keys a ++ k ∷ z) (keys-castʳ b q)

keys-joinˡ⁺ : ∀ {l u hˡ hʳ h} k (t₁ : Grown l (# k) hˡ) (t₃ : AVL (# k) u hʳ)
              (bal : hˡ ∼ hʳ ⊔ h) →
              keys (snd (joinˡ⁺ k t₁ t₃ bal)) ≡ keys (snd t₁) ++ k ∷ keys t₃
keys-joinˡ⁺ k₂ (0# , t₁) t₃ bal = refl
keys-joinˡ⁺ k₂ (1# , t₁) t₃ ∼0  = refl
keys-joinˡ⁺ k₂ (1# , t₁) t₃ ∼+  = refl
keys-joinˡ⁺ k₄ (1# , node k₂ t₁ t₃ ∼-) t₅ ∼- = rot₁ (keys t₁) k₂ (keys t₃) k₄ (keys t₅)
keys-joinˡ⁺ k₄ (1# , node k₂ t₁ t₃ ∼0) t₅ ∼- = rot₁ (keys t₁) k₂ (keys t₃) k₄ (keys t₅)
keys-joinˡ⁺ k₆ (1# , node k₂ t₁ (node k₄ t₃ t₅ bal) ∼+) t₇ ∼- =
  trans (rot₂ (keys t₁) k₂ (keys t₃) k₄ (keys t₅) k₆ (keys t₇))
        (sym (++-assoc (keys t₁) (k₂ ∷ (keys t₃ ++ k₄ ∷ keys t₅)) (k₆ ∷ keys t₇)))

keys-joinʳ⁺ : ∀ {l u hˡ hʳ h} k (t₁ : AVL l (# k) hˡ) (t₃ : Grown (# k) u hʳ)
              (bal : hˡ ∼ hʳ ⊔ h) →
              keys (snd (joinʳ⁺ k t₁ t₃ bal)) ≡ keys t₁ ++ k ∷ keys (snd t₃)
keys-joinʳ⁺ k₂ t₁ (0# , t₃) bal = refl
keys-joinʳ⁺ k₂ t₁ (1# , t₃) ∼0  = refl
keys-joinʳ⁺ k₂ t₁ (1# , t₃) ∼-  = refl
keys-joinʳ⁺ k₂ t₁ (1# , node k₄ t₃ t₅ ∼+) ∼+ = sym (rot₁ (keys t₁) k₂ (keys t₃) k₄ (keys t₅))
keys-joinʳ⁺ k₂ t₁ (1# , node k₄ t₃ t₅ ∼0) ∼+ = sym (rot₁ (keys t₁) k₂ (keys t₃) k₄ (keys t₅))
keys-joinʳ⁺ k₂ t₁ (1# , node k₆ (node k₄ t₃ t₅ bal) t₇ ∼-) ∼+ =
  rot₂ (keys t₁) k₂ (keys t₃) k₄ (keys t₅) k₆ (keys t₇)

keys-joinˡ⁻ : ∀ {l u} hˡ {hʳ h} k (t₁ : Shrunk l (# k) hˡ) (t₃ : AVL (# k) u hʳ)
              (bal : hˡ ∼ hʳ ⊔ h) →
              keys (snd (joinˡ⁻ hˡ k t₁ t₃ bal)) ≡ keys (snd t₁) ++ k ∷ keys t₃
keys-joinˡ⁻ zero    k₂ (0# , t₁) t₃ bal = refl
keys-joinˡ⁻ zero    k₂ (1# , t₁) t₃ bal = refl
keys-joinˡ⁻ (suc _) k₂ (0# , t₁) t₃ ∼+  = keys-joinʳ⁺ k₂ t₁ (1# , t₃) ∼+
keys-joinˡ⁻ (suc _) k₂ (0# , t₁) t₃ ∼0  = refl
keys-joinˡ⁻ (suc _) k₂ (0# , t₁) t₃ ∼-  = refl
keys-joinˡ⁻ (suc _) k₂ (1# , t₁) t₃ bal = refl

keys-joinʳ⁻ : ∀ {l u hˡ} hʳ {h} k (t₁ : AVL l (# k) hˡ) (t₃ : Shrunk (# k) u hʳ)
              (bal : hˡ ∼ hʳ ⊔ h) →
              keys (snd (joinʳ⁻ hʳ k t₁ t₃ bal)) ≡ keys t₁ ++ k ∷ keys (snd t₃)
keys-joinʳ⁻ zero    k₂ t₁ (0# , t₃) bal = refl
keys-joinʳ⁻ zero    k₂ t₁ (1# , t₃) bal = refl
keys-joinʳ⁻ (suc _) k₂ t₁ (0# , t₃) ∼-  = keys-joinˡ⁺ k₂ (1# , t₁) t₃ ∼-
keys-joinʳ⁻ (suc _) k₂ t₁ (0# , t₃) ∼0  = refl
keys-joinʳ⁻ (suc _) k₂ t₁ (0# , t₃) ∼+  = refl
keys-joinʳ⁻ (suc _) k₂ t₁ (1# , t₃) bal = refl

-- The least key comes first in the key list.
keys-headTail : ∀ {l u h} (t : AVL l u (suc h)) →
                HeadTail.key (headTail t) ∷ keys (snd (HeadTail.rest (headTail t))) ≡ keys t
keys-headTail (node k₁ (leaf _) t₂ ∼+) = refl
keys-headTail (node k₁ (leaf _) t₂ ∼0) = refl
keys-headTail (node k₃ (node k₁ t₀ t₂ b) t₄ bal)
  with headTail (node k₁ t₀ t₂ b) | keys-headTail (node k₁ t₀ t₂ b)
... | headtail k _ t | ih =
  trans (cong (k ∷_) (keys-joinˡ⁻ _ k₃ t t₄ bal))
        (cong (_++ k₃ ∷ keys t₄) ih)

keys-join : ∀ {l m u hˡ hʳ h} (t₁ : AVL l (# m) hˡ) (t₂ : AVL (# m) u hʳ)
            (bal : hˡ ∼ hʳ ⊔ h) → keys (snd (join t₁ t₂ bal)) ≡ keys t₁ ++ keys t₂
keys-join t₁ (leaf m<u) ∼0 = trans (keys-castʳ t₁ m<u) (sym (++-[] (keys t₁)))
keys-join t₁ (leaf m<u) ∼- = trans (keys-castʳ t₁ m<u) (sym (++-[] (keys t₁)))
keys-join t₁ (node k t₂ t₃ b) bal
  with headTail (node k t₂ t₃ b) | keys-headTail (node k t₂ t₃ b)
... | headtail k₂ m<k₂ t | ih =
  trans (keys-joinʳ⁻ _ k₂ (castʳ t₁ m<k₂) t bal)
        (trans (cong (_++ k₂ ∷ keys (snd t)) (keys-castʳ t₁ m<k₂))
               (cong (keys t₁ ++_) ih))

------------------------------------------------------------------------
-- The model: insertion into and deletion from a sorted list

insertL : Nat → List Nat → List Nat
insertL x [] = x ∷ []
insertL x (y ∷ ys) with tri x y
... | lt _ = x ∷ y ∷ ys
... | eq _ = y ∷ ys
... | gt _ = y ∷ insertL x ys

deleteL : Nat → List Nat → List Nat
deleteL x [] = []
deleteL x (y ∷ ys) with tri x y
... | lt _ = y ∷ ys
... | eq _ = ys
... | gt _ = y ∷ deleteL x ys

-- Keys below x are passed over.
skip-insert : ∀ {l x xs} zs → Ordered l xs (# x) → insertL x (xs ++ zs) ≡ xs ++ insertL x zs
skip-insert zs (nil _) = refl
skip-insert {x = x} zs (cons {x = y} _ o) with tri x y
... | lt x<y  = ⊥-elim (<-irrefl (<-trans x<y (unwrap (ordered-bound o))))
... | eq refl = ⊥-elim (<-irrefl (unwrap (ordered-bound o)))
... | gt _    = cong (y ∷_) (skip-insert zs o)

skip-delete : ∀ {l x xs} zs → Ordered l xs (# x) → deleteL x (xs ++ zs) ≡ xs ++ deleteL x zs
skip-delete zs (nil _) = refl
skip-delete {x = x} zs (cons {x = y} _ o) with tri x y
... | lt x<y  = ⊥-elim (<-irrefl (<-trans x<y (unwrap (ordered-bound o))))
... | eq refl = ⊥-elim (<-irrefl (unwrap (ordered-bound o)))
... | gt _    = cong (y ∷_) (skip-delete zs o)

-- A key below k is placed (or found absent) before k.
front-insert : ∀ {x k} xs ys → x < k → insertL x (xs ++ k ∷ ys) ≡ insertL x xs ++ k ∷ ys
front-insert {x} {k} [] ys x<k with tri x k
... | lt _    = refl
... | eq refl = ⊥-elim (<-irrefl x<k)
... | gt k<x  = ⊥-elim (<-irrefl (<-trans x<k k<x))
front-insert {x} (y ∷ xs) ys x<k with tri x y
... | lt _ = refl
... | eq _ = refl
... | gt _ = cong (y ∷_) (front-insert xs ys x<k)

front-delete : ∀ {x k} xs ys → x < k → deleteL x (xs ++ k ∷ ys) ≡ deleteL x xs ++ k ∷ ys
front-delete {x} {k} [] ys x<k with tri x k
... | lt _    = refl
... | eq refl = ⊥-elim (<-irrefl x<k)
... | gt k<x  = ⊥-elim (<-irrefl (<-trans x<k k<x))
front-delete {x} (y ∷ xs) ys x<k with tri x y
... | lt _ = refl
... | eq _ = refl
... | gt _ = cong (y ∷_) (front-delete xs ys x<k)

-- At the key itself, and past it.
at-insert : ∀ k ys → insertL k (k ∷ ys) ≡ k ∷ ys
at-insert k ys with tri k k
... | lt k<k = ⊥-elim (<-irrefl k<k)
... | eq _   = refl
... | gt k<k = ⊥-elim (<-irrefl k<k)

at-delete : ∀ k ys → deleteL k (k ∷ ys) ≡ ys
at-delete k ys with tri k k
... | lt k<k = ⊥-elim (<-irrefl k<k)
... | eq _   = refl
... | gt k<k = ⊥-elim (<-irrefl k<k)

past-insert : ∀ {x k} ys → k < x → insertL x (k ∷ ys) ≡ k ∷ insertL x ys
past-insert {x} {k} ys k<x with tri x k
... | lt x<k  = ⊥-elim (<-irrefl (<-trans x<k k<x))
... | eq refl = ⊥-elim (<-irrefl k<x)
... | gt _    = refl

past-delete : ∀ {x k} ys → k < x → deleteL x (k ∷ ys) ≡ k ∷ deleteL x ys
past-delete {x} {k} ys k<x with tri x k
... | lt x<k  = ⊥-elim (<-irrefl (<-trans x<k k<x))
... | eq refl = ⊥-elim (<-irrefl k<x)
... | gt _    = refl

------------------------------------------------------------------------
-- Main theorems: the tree operations refine the sorted-list operations

insert-keys : ∀ {l u h} x lx xu (t : AVL l u h) →
              keys (snd (insert x lx xu t)) ≡ insertL x (keys t)
insert-keys x lx xu (leaf _) = refl
insert-keys x lx xu (node k a b bal) with tri x k
... | lt x<k =
  trans (keys-joinˡ⁺ k (insert x lx (#<# x<k) a) b bal)
        (trans (cong (_++ k ∷ keys b) (insert-keys x lx (#<# x<k) a))
               (sym (front-insert (keys a) (keys b) x<k)))
... | eq refl =
  sym (trans (skip-insert (x ∷ keys b) (keys-ordered a))
             (cong (keys a ++_) (at-insert x (keys b))))
... | gt k<x =
  trans (keys-joinʳ⁺ k a (insert x (#<# k<x) xu b) bal)
        (trans (cong (λ z → keys a ++ k ∷ z) (insert-keys x (#<# k<x) xu b))
               (sym (trans (skip-insert (k ∷ keys b) (widen (keys-ordered a) (#<# k<x)))
                           (cong (keys a ++_) (past-insert (keys b) k<x)))))

delete-keys : ∀ {l u h} x (t : AVL l u h) → keys (snd (delete x t)) ≡ deleteL x (keys t)
delete-keys x (leaf _) = refl
delete-keys x (node k a b bal) with tri x k
... | lt x<k =
  trans (keys-joinˡ⁻ _ k (delete x a) b bal)
        (trans (cong (_++ k ∷ keys b) (delete-keys x a))
               (sym (front-delete (keys a) (keys b) x<k)))
... | eq refl =
  trans (keys-join a b bal)
        (sym (trans (skip-delete (x ∷ keys b) (keys-ordered a))
                    (cong (keys a ++_) (at-delete x (keys b)))))
... | gt k<x =
  trans (keys-joinʳ⁻ _ k a (delete x b) bal)
        (trans (cong (λ z → keys a ++ k ∷ z) (delete-keys x b))
               (sym (trans (skip-delete (k ∷ keys b) (widen (keys-ordered a) (#<# k<x)))
                           (cong (keys a ++_) (past-delete (keys b) k<x)))))

------------------------------------------------------------------------
-- A whole tree, and examples

record Tree : Set where
  constructor tree
  field
    {height} : Nat
    root     : AVL -∞ +∞ height

empty : Tree
empty = tree (leaf -∞<+∞)

add : Nat → Tree → Tree
add x (tree t) = tree (snd (insert x -∞<# #<+∞ t))

remove : Nat → Tree → Tree
remove x (tree t) = tree (snd (delete x t))

fromList : List Nat → Tree
fromList []       = empty
fromList (x ∷ xs) = add x (fromList xs)

contents : Tree → List Nat
contents (tree t) = keys t

-- Inserting 7, 6, …, 1 in turn keeps the tree perfectly balanced.
ascending : Tree
ascending = fromList (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [])

height-3 : Tree.height ascending ≡ 3
height-3 = refl

in-order : contents ascending ≡ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []
in-order = refl

-- Removing the root and two more keys rebalances on the way out.
thinned : Tree
thinned = remove 1 (remove 2 (remove 4 ascending))

thinned-contents : contents thinned ≡ 3 ∷ 5 ∷ 6 ∷ 7 ∷ []
thinned-contents = refl

thinned-height : Tree.height thinned ≡ 3
thinned-height = refl

found : member 6 (Tree.root thinned) ≡ true
found = refl

gone : member 4 (Tree.root thinned) ≡ false
gone = refl
