module search_trees where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Logic and the order on the naturals

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

infix  3 ¬_
infixr 1 _⊎_
infix  4 _≤_ _<_ _<ᴮ_ _∈_
infixr 5 _++_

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

-- Trichotomy, with evidence for the case that holds.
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
-- Search trees whose keys lie strictly between l and u
--
-- The left subtree is bounded above by the key and the right subtree
-- below by it, so every tree is ordered and holds each key at most once.

data BST (l u : Bound) : Set where
  leaf : l <ᴮ u → BST l u
  node : (k : Nat) → BST l (# k) → BST (# k) u → BST l u

Tree : Set
Tree = BST -∞ +∞

bounds : ∀ {l u} → BST l u → l <ᴮ u
bounds (leaf p)     = p
bounds (node k a b) = <ᴮ-trans (bounds a) (bounds b)

------------------------------------------------------------------------
-- Operations

member : ∀ {l u} → Nat → BST l u → Bool
member x (leaf _) = false
member x (node k a b) with tri x k
... | lt _ = member x a
... | eq _ = true
... | gt _ = member x b

-- Insertion; a key already present is left alone.
insert : ∀ {l u} (x : Nat) → l <ᴮ # x → # x <ᴮ u → BST l u → BST l u
insert x lx xu (leaf _) = node x (leaf lx) (leaf xu)
insert x lx xu (node k a b) with tri x k
... | lt x<k = node k (insert x lx (#<# x<k) a) b
... | eq _   = node k a b
... | gt k<x = node k a (insert x (#<# k<x) xu b)

-- Loosen the upper bound of a tree.
castʳ : ∀ {l m u} → BST l m → m <ᴮ u → BST l u
castʳ (leaf p)     q = leaf (<ᴮ-trans p q)
castʳ (node k a b) q = node k a (castʳ b q)

-- The least key of a nonempty tree, and the tree without it.
record Split (l u : Bound) : Set where
  constructor split
  field
    key   : Nat
    below : l <ᴮ # key
    rest  : BST (# key) u

attach : ∀ {l u} (k : Nat) → Split l (# k) → BST (# k) u → Split l u
attach k (split m lm r) b = split m lm (node k r b)

popMin : ∀ {l u} (k : Nat) → BST l (# k) → BST (# k) u → Split l u
popMin k (leaf p)       b = split k p b
popMin k (node j a₁ a₂) b = attach k (popMin j a₁ a₂) b

-- Join two trees separated by a key: the least key on the right takes
-- the place of the separator.
graft : ∀ {l k u} → BST l (# k) → Split (# k) u → BST l u
graft a (split m km r) = node m (castʳ a km) r

join : ∀ {l k u} → BST l (# k) → BST (# k) u → BST l u
join a (leaf p)       = castʳ a p
join a (node j b₁ b₂) = graft a (popMin j b₁ b₂)

delete : ∀ {l u} → Nat → BST l u → BST l u
delete x (leaf p) = leaf p
delete x (node k a b) with tri x k
... | lt _ = node k (delete x a) b
... | eq _ = join a b
... | gt _ = node k a (delete x b)

------------------------------------------------------------------------
-- Membership

data _∈_ (x : Nat) {l u : Bound} : BST l u → Set where
  here  : ∀ {a b} → x ∈ node x a b
  left  : ∀ {k a b} → x ∈ a → x ∈ node k a b
  right : ∀ {k a b} → x ∈ b → x ∈ node k a b

-- Every member lies within the bounds of its tree.
lower : ∀ {x l u} {t : BST l u} → x ∈ t → l <ᴮ # x
lower (here {a = a})    = bounds a
lower (left m)          = lower m
lower (right {a = a} m) = <ᴮ-trans (bounds a) (lower m)

upper : ∀ {x l u} {t : BST l u} → x ∈ t → # x <ᴮ u
upper (here {b = b})   = bounds b
upper (left {b = b} m) = <ᴮ-trans (upper m) (bounds b)
upper (right m)        = upper m

-- The search answers true exactly for members.
member-sound : ∀ {x l u} (t : BST l u) → member x t ≡ true → x ∈ t
member-sound (leaf _) ()
member-sound {x} (node k a b) p with tri x k
... | lt _    = left (member-sound a p)
... | eq refl = here
... | gt _    = right (member-sound b p)

member-complete : ∀ {x l u} {t : BST l u} → x ∈ t → member x t ≡ true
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
-- Insertion adds exactly its key

insert-∈ : ∀ {x l u} lx xu (t : BST l u) → x ∈ insert x lx xu t
insert-∈ lx xu (leaf _) = here
insert-∈ {x} lx xu (node k a b) with tri x k
... | lt _    = left (insert-∈ lx _ a)
... | eq refl = here
... | gt _    = right (insert-∈ _ xu b)

insert-⊇ : ∀ {x y l u} lx xu {t : BST l u} → y ∈ t → y ∈ insert x lx xu t
insert-⊇ {x} lx xu {node k a b} m with tri x k
insert-⊇ lx xu here      | lt _ = here
insert-⊇ lx xu (left m)  | lt _ = left (insert-⊇ lx _ m)
insert-⊇ lx xu (right m) | lt _ = right m
insert-⊇ lx xu m         | eq _ = m
insert-⊇ lx xu here      | gt _ = here
insert-⊇ lx xu (left m)  | gt _ = left m
insert-⊇ lx xu (right m) | gt _ = right (insert-⊇ _ xu m)

insert-⊆ : ∀ {x y l u} lx xu (t : BST l u) → y ∈ insert x lx xu t → y ≡ x ⊎ y ∈ t
insert-⊆ lx xu (leaf _) here = inj₁ refl
insert-⊆ lx xu (leaf _) (left ())
insert-⊆ lx xu (leaf _) (right ())
insert-⊆ {x} lx xu (node k a b) m with tri x k
insert-⊆ lx xu (node k a b) here      | lt _ = inj₂ here
insert-⊆ lx xu (node k a b) (left m)  | lt _ with insert-⊆ lx _ a m
... | inj₁ e = inj₁ e
... | inj₂ n = inj₂ (left n)
insert-⊆ lx xu (node k a b) (right m) | lt _ = inj₂ (right m)
insert-⊆ lx xu (node k a b) m         | eq _ = inj₂ m
insert-⊆ lx xu (node k a b) here      | gt _ = inj₂ here
insert-⊆ lx xu (node k a b) (left m)  | gt _ = inj₂ (left m)
insert-⊆ lx xu (node k a b) (right m) | gt _ with insert-⊆ _ xu b m
... | inj₁ e = inj₁ e
... | inj₂ n = inj₂ (right n)

------------------------------------------------------------------------
-- Deletion removes exactly its key

castʳ-⊇ : ∀ {x l m u} {t : BST l m} (q : m <ᴮ u) → x ∈ t → x ∈ castʳ t q
castʳ-⊇ q here      = here
castʳ-⊇ q (left n)  = left n
castʳ-⊇ q (right n) = right (castʳ-⊇ q n)

castʳ-⊆ : ∀ {x l m u} (t : BST l m) (q : m <ᴮ u) → x ∈ castʳ t q → x ∈ t
castʳ-⊆ (leaf _)     q ()
castʳ-⊆ (node k a b) q here      = here
castʳ-⊆ (node k a b) q (left n)  = left n
castʳ-⊆ (node k a b) q (right n) = right (castʳ-⊆ b q n)

-- What a split holds, as a predicate on keys.
_∈ˢ_ : ∀ {l u} → Nat → Split l u → Set
y ∈ˢ split m _ r = y ≡ m ⊎ y ∈ r

popMin-⊆ : ∀ {y l u} k (a : BST l (# k)) (b : BST (# k) u) →
           y ∈ node k a b → y ∈ˢ popMin k a b
popMin-⊆ k (leaf _) b here      = inj₁ refl
popMin-⊆ k (leaf _) b (left ())
popMin-⊆ k (leaf _) b (right n) = inj₂ n
popMin-⊆ {y} {l} k (node j a₁ a₂) b n = go (popMin j a₁ a₂) n (popMin-⊆ j a₁ a₂)
  where
    go : (s : Split l (# k)) → y ∈ node k (node j a₁ a₂) b →
         (∀ {z} → z ∈ node j a₁ a₂ → z ∈ˢ s) → y ∈ˢ attach k s b
    go (split m lm r) here      ih = inj₂ here
    go (split m lm r) (left n)  ih with ih n
    ... | inj₁ e = inj₁ e
    ... | inj₂ o = inj₂ (left o)
    go (split m lm r) (right n) ih = inj₂ (right n)

popMin-⊇ : ∀ {y l u} k (a : BST l (# k)) (b : BST (# k) u) →
           y ∈ˢ popMin k a b → y ∈ node k a b
popMin-⊇ k (leaf _) b (inj₁ refl) = here
popMin-⊇ k (leaf _) b (inj₂ n)    = right n
popMin-⊇ {y} {l} k (node j a₁ a₂) b n = go (popMin j a₁ a₂) n (popMin-⊇ j a₁ a₂)
  where
    go : (s : Split l (# k)) → y ∈ˢ attach k s b →
         (∀ {z} → z ∈ˢ s → z ∈ node j a₁ a₂) → y ∈ node k (node j a₁ a₂) b
    go (split m lm r) (inj₁ e)         ih = left (ih (inj₁ e))
    go (split m lm r) (inj₂ here)      ih = here
    go (split m lm r) (inj₂ (left o))  ih = left (ih (inj₂ o))
    go (split m lm r) (inj₂ (right o)) ih = right o

-- A join holds the members of both sides, and nothing else.
join-⊇ˡ : ∀ {y l k u} {a : BST l (# k)} (b : BST (# k) u) → y ∈ a → y ∈ join a b
join-⊇ˡ (leaf p)       n = castʳ-⊇ p n
join-⊇ˡ (node j b₁ b₂) n = go (popMin j b₁ b₂)
  where
    go : ∀ s → _ ∈ graft _ s
    go (split m km r) = left (castʳ-⊇ km n)

join-⊇ʳ : ∀ {y l k u} (a : BST l (# k)) {b : BST (# k) u} → y ∈ b → y ∈ join a b
join-⊇ʳ {y} {u = u} a {node j b₁ b₂} n = go (popMin j b₁ b₂) (popMin-⊆ j b₁ b₂ n)
  where
    go : (s : Split _ u) → y ∈ˢ s → y ∈ graft a s
    go (split m km r) (inj₁ refl) = here
    go (split m km r) (inj₂ o)    = right o

join-⊆ : ∀ {y l k u} (a : BST l (# k)) (b : BST (# k) u) → y ∈ join a b → y ∈ a ⊎ y ∈ b
join-⊆ a (leaf p) n = inj₁ (castʳ-⊆ a p n)
join-⊆ {y} {u = u} a (node j b₁ b₂) n = go (popMin j b₁ b₂) n (popMin-⊇ j b₁ b₂)
  where
    go : (s : Split _ u) → y ∈ graft a s → (∀ {z} → z ∈ˢ s → z ∈ node j b₁ b₂) →
         y ∈ a ⊎ y ∈ node j b₁ b₂
    go (split m km r) here      back = inj₂ (back (inj₁ refl))
    go (split m km r) (left o)  back = inj₁ (castʳ-⊆ a km o)
    go (split m km r) (right o) back = inj₂ (back (inj₂ o))

-- The separator of a join is strictly between its sides, so it is not
-- a member.
join-∉ : ∀ {l k u} (a : BST l (# k)) (b : BST (# k) u) → ¬ k ∈ join a b
join-∉ a b n with join-⊆ a b n
... | inj₁ o = <-irrefl (unwrap (upper o))
... | inj₂ o = <-irrefl (unwrap (lower o))

delete-∉ : ∀ {x l u} (t : BST l u) → ¬ x ∈ delete x t
delete-∉ (leaf _) ()
delete-∉ {x} (node k a b) n with tri x k
delete-∉ (node k a b) here      | lt x<k = <-irrefl x<k
delete-∉ (node k a b) (left n)  | lt _   = delete-∉ a n
delete-∉ (node k a b) (right n) | lt x<k = <-irrefl (<-trans x<k (unwrap (lower n)))
delete-∉ (node k a b) n         | eq refl = join-∉ a b n
delete-∉ (node k a b) here      | gt k<x = <-irrefl k<x
delete-∉ (node k a b) (left n)  | gt k<x = <-irrefl (<-trans k<x (unwrap (upper n)))
delete-∉ (node k a b) (right n) | gt _   = delete-∉ b n

delete-⊆ : ∀ {x y l u} (t : BST l u) → y ∈ delete x t → y ∈ t
delete-⊆ (leaf _) ()
delete-⊆ {x} (node k a b) n with tri x k
delete-⊆ (node k a b) here      | lt _ = here
delete-⊆ (node k a b) (left n)  | lt _ = left (delete-⊆ a n)
delete-⊆ (node k a b) (right n) | lt _ = right n
delete-⊆ (node k a b) n         | eq _ with join-⊆ a b n
... | inj₁ o = left o
... | inj₂ o = right o
delete-⊆ (node k a b) here      | gt _ = here
delete-⊆ (node k a b) (left n)  | gt _ = left n
delete-⊆ (node k a b) (right n) | gt _ = right (delete-⊆ b n)

delete-⊇ : ∀ {x y l u} {t : BST l u} → y ∈ t → ¬ y ≡ x → y ∈ delete x t
delete-⊇ {x} {t = node k a b} n y≢x with tri x k
delete-⊇ here      y≢x | lt _    = here
delete-⊇ (left n)  y≢x | lt _    = left (delete-⊇ n y≢x)
delete-⊇ (right n) y≢x | lt _    = right n
delete-⊇ here      y≢x | eq refl = ⊥-elim (y≢x refl)
delete-⊇ {t = node k a b} (left n)  y≢x | eq refl = join-⊇ˡ b n
delete-⊇ {t = node k a b} (right n) y≢x | eq refl = join-⊇ʳ a n
delete-⊇ here      y≢x | gt _    = here
delete-⊇ (left n)  y≢x | gt _    = left n
delete-⊇ (right n) y≢x | gt _    = right (delete-⊇ n y≢x)

------------------------------------------------------------------------
-- The laws in terms of the search

-- Booleans that are true together are equal.
bool-ext : ∀ {b c : Bool} → (b ≡ true → c ≡ true) → (c ≡ true → b ≡ true) → b ≡ c
bool-ext {true}  {true}  f g = refl
bool-ext {false} {false} f g = refl
bool-ext {true}  {false} f g with f refl
... | ()
bool-ext {false} {true}  f g with g refl
... | ()

-- Two trees with the same members answer every search alike.
same-search : ∀ {x l u l′ u′} (s : BST l u) (t : BST l′ u′) →
              (x ∈ s → x ∈ t) → (x ∈ t → x ∈ s) → member x s ≡ member x t
same-search s t st ts =
  bool-ext (λ p → member-complete (st (member-sound s p)))
           (λ p → member-complete (ts (member-sound t p)))

lookup-insert : ∀ {x l u} lx xu (t : BST l u) → member x (insert x lx xu t) ≡ true
lookup-insert lx xu t = member-complete (insert-∈ lx xu t)

lookup-insert-other : ∀ {x y l u} lx xu (t : BST l u) → ¬ y ≡ x →
                      member y (insert x lx xu t) ≡ member y t
lookup-insert-other lx xu t y≢x =
  same-search (insert _ lx xu t) t
    (λ n → from (insert-⊆ lx xu t n)) (insert-⊇ lx xu)
  where from : _ ⊎ _ → _
        from (inj₁ e) = ⊥-elim (y≢x e)
        from (inj₂ n) = n

lookup-delete : ∀ {x l u} (t : BST l u) → member x (delete x t) ≡ false
lookup-delete {x} t with member x (delete x t) | member-sound {x} (delete x t)
... | false | _ = refl
... | true  | p = ⊥-elim (delete-∉ t (p refl))

lookup-delete-other : ∀ {x y l u} (t : BST l u) → ¬ y ≡ x →
                      member y (delete x t) ≡ member y t
lookup-delete-other t y≢x =
  same-search (delete _ t) t (delete-⊆ t) (λ n → delete-⊇ n y≢x)

------------------------------------------------------------------------
-- In-order traversal lists the keys in increasing order

_++_ : List Nat → List Nat → List Nat
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

toList : ∀ {l u} → BST l u → List Nat
toList (leaf _)     = []
toList (node k a b) = toList a ++ (k ∷ toList b)

-- Strictly increasing lists between two bounds.
data Ordered (l : Bound) : List Nat → Bound → Set where
  nil  : ∀ {u} → l <ᴮ u → Ordered l [] u
  cons : ∀ {x xs u} → l <ᴮ # x → Ordered (# x) xs u → Ordered l (x ∷ xs) u

splice : ∀ {l k u xs ys} → Ordered l xs (# k) → Ordered (# k) ys u →
         Ordered l (xs ++ (k ∷ ys)) u
splice (nil p)    q = cons p q
splice (cons p o) q = cons p (splice o q)

toList-ordered : ∀ {l u} (t : BST l u) → Ordered l (toList t) u
toList-ordered (leaf p)     = nil p
toList-ordered (node k a b) = splice (toList-ordered a) (toList-ordered b)

------------------------------------------------------------------------
-- Examples

fromList : List Nat → Tree
fromList []       = leaf -∞<+∞
fromList (x ∷ xs) = insert x -∞<# #<+∞ (fromList xs)

example : Tree
example = fromList (5 ∷ 2 ∷ 8 ∷ 1 ∷ 9 ∷ 3 ∷ 5 ∷ [])

sorted : toList example ≡ 1 ∷ 2 ∷ 3 ∷ 5 ∷ 8 ∷ 9 ∷ []
sorted = refl

finds : member 8 example ≡ true
finds = refl

misses : member 4 example ≡ false
misses = refl

-- Deleting the root 5 promotes its successor 8.
without-root : toList (delete 5 example) ≡ 1 ∷ 2 ∷ 3 ∷ 8 ∷ 9 ∷ []
without-root = refl

without-root-member : member 5 (delete 5 example) ≡ false
without-root-member = lookup-delete {x = 5} example
