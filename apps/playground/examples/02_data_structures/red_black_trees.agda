module red_black_trees where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Red-black trees with insertion and deletion. The type of a tree records
-- its root colour, its black height and the open interval its keys lie in,
-- so every tree the functions below build is balanced and ordered by
-- construction: red nodes have black children, both subtrees of a node have
-- the same black height, and keys increase strictly from left to right.
--
-- Insertion follows Okasaki and deletion follows Kahrs ("Red-black trees
-- with types", 2001). Their temporary violations have types of their own.
--
-- Proved below:
--   * invariants: colour, black height and order, by the types alone;
--   * member-sound, member-complete: search decides membership;
--   * insert-correct, delete-correct: the in-order list of keys changes as
--     a sorted list does under insertion and deletion.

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

-- A valid tree of black height n with any root colour.
data Some (l u : Bound) (n : Nat) : Set where
  some : ∀ {c} → RB l u c n → Some l u n

-- A tree that may break one rule at its root: a red node whose children
-- may be red. Both algorithms hand such a tree to the parent, which
-- repairs it.
data Almost (l u : Bound) (n : Nat) : Set where
  fine       : ∀ {c} → RB l u c n → Almost l u n
  infraction : ∀ {c d} (x : Nat) → RB l (# x) c n → RB (# x) u d n → Almost l u n

forget : ∀ {l u n} → Some l u n → Almost l u n
forget (some t) = fine t

-- A red node over children of any colour.
redˡ : ∀ {l u c n} (y : Nat) → Some l (# y) n → RB (# y) u c n → Almost l u n
redˡ y (some a) b = infraction y a b

redʳ : ∀ {l u c n} (y : Nat) → RB l (# y) c n → Some (# y) u n → Almost l u n
redʳ y a (some b) = infraction y a b

------------------------------------------------------------------------
-- Rebalancing

-- Okasaki's balance: a black node over an infraction becomes a red node
-- over two black ones. The black height is unchanged.
balanceˡ : ∀ {l u c n} (y : Nat) → Almost l (# y) n → RB (# y) u c n → Some l u (suc n)
balanceˡ y (fine a) r = some (black y a r)
balanceˡ z (infraction y (red x a b) c) d = some (red y (black x a b) (black z c d))
balanceˡ z (infraction x a (red y b c)) d = some (red y (black x a b) (black z c d))
balanceˡ y (infraction {black} {black} x a b) r = some (black y (red x a b) r)

balanceʳ : ∀ {l u c n} (y : Nat) → RB l (# y) c n → Almost (# y) u n → Some l u (suc n)
balanceʳ y l (fine r) = some (black y l r)
balanceʳ x a (infraction z (red y b c) d) = some (red y (black x a b) (black z c d))
balanceʳ x a (infraction y b (red z c d)) = some (red y (black x a b) (black z c d))
balanceʳ y l (infraction {black} {black} x a b) = some (black y l (red x a b))

-- Kahrs's repair after deletion: the left subtree has become one black
-- level shorter than the right one. With a black right sibling the result
-- is valid; with a red one it may be an infraction.
balleftᴮ : ∀ {l u n} (y : Nat) → Almost l (# y) n → RB (# y) u black (suc n) → Some l u (suc n)
balleftᴮ y (infraction x a b) c = some (red y (black x a b) c)
balleftᴮ y (fine (red x a b)) c = some (red y (black x a b) c)
balleftᴮ y (fine a) (black z b c) = balanceʳ y a (infraction z b c)

balleft : ∀ {l u c n} (y : Nat) → Almost l (# y) n → RB (# y) u c (suc n) → Almost l u (suc n)
balleft y (infraction x a b) c = infraction y (black x a b) c
balleft y (fine (red x a b)) c = infraction y (black x a b) c
balleft y a (black z b c) = forget (balleftᴮ y a (black z b c))
balleft y (fine a) (red z (black w b c) (black v d e)) =
  redʳ w (black y a b) (balanceʳ z c (infraction v d e))

balrightᴮ : ∀ {l u n} (y : Nat) → RB l (# y) black (suc n) → Almost (# y) u n → Some l u (suc n)
balrightᴮ y a (infraction z b c) = some (red y a (black z b c))
balrightᴮ y a (fine (red z b c)) = some (red y a (black z b c))
balrightᴮ y (black x a b) (fine c) = balanceˡ y (infraction x a b) c

balright : ∀ {l u c n} (y : Nat) → RB l (# y) c (suc n) → Almost (# y) u n → Almost l u (suc n)
balright y a (infraction z b c) = infraction y a (black z b c)
balright y a (fine (red z b c)) = infraction y a (black z b c)
balright y (black x a b) c = forget (balrightᴮ y (black x a b) c)
balright y (red x (black v a b) (black w c d)) (fine e) =
  redˡ w (balanceˡ x (infraction v a b) c) (black y d e)

------------------------------------------------------------------------
-- Insertion

-- Inserting into a black tree gives a valid tree; into any tree, at worst
-- an infraction at the root. A key already present is left alone.
insᴮ : ∀ {l u n} (x : Nat) → l <ᴮ # x → # x <ᴮ u → RB l u black n → Some l u n
ins  : ∀ {l u c n} (x : Nat) → l <ᴮ # x → # x <ᴮ u → RB l u c n → Almost l u n

insᴮ x lx xu (leaf _) = some (red x (leaf lx) (leaf xu))
insᴮ x lx xu (black y a b) with tri x y
... | lt x<y = balanceˡ y (ins x lx (#<# x<y) a) b
... | eq _   = some (black y a b)
... | gt y<x = balanceʳ y a (ins x (#<# y<x) xu b)

ins x lx xu (leaf p)      = forget (insᴮ x lx xu (leaf p))
ins x lx xu (black y a b) = forget (insᴮ x lx xu (black y a b))
ins x lx xu (red y a b) with tri x y
... | lt x<y = redˡ y (insᴮ x lx (#<# x<y) a) b
... | eq _   = fine (red y a b)
... | gt y<x = redʳ y a (insᴮ x (#<# y<x) xu b)

------------------------------------------------------------------------
-- Deletion

-- Joining the two subtrees of a deleted node. Two black trees join into a
-- valid tree; any two trees join into at worst an infraction.
appᴮ : ∀ {l m u n} → RB l m black n → RB m u black n → Some l u n
app  : ∀ {l m u c d n} → RB l m c n → RB m u d n → Almost l u n

appᴮ (leaf p) (leaf q) = some (leaf (<ᴮ-trans p q))
appᴮ (black x a b) (black y c d) with app b c
... | infraction z b′ c′ = some (red z (black x a b′) (black y c′ d))
... | fine (red z b′ c′) = some (red z (black x a b′) (black y c′ d))
... | fine bc            = balleftᴮ x (fine a) (black y bc d)

app (red x a b) (red y c d) with appᴮ b c
... | some (red z b′ c′)   = infraction z (red x a b′) (red y c′ d)
... | some (leaf p)        = infraction x a (red y (leaf p) d)
... | some (black z b′ c′) = infraction x a (red y (black z b′ c′) d)
app (red x a b) (leaf q)      = redʳ x a (appᴮ b (leaf q))
app (red x a b) (black y c d) = redʳ x a (appᴮ b (black y c d))
app (leaf p)      (red y c d) = redˡ y (appᴮ (leaf p) c) d
app (black x a b) (red y c d) = redˡ y (appᴮ (black x a b) c) d
app (leaf p)      (leaf q)      = forget (appᴮ (leaf p) (leaf q))
app (black x a b) (black y c d) = forget (appᴮ (black x a b) (black y c d))

-- Deleting from a red node keeps the black height and gives a valid tree.
-- Deleting from a black node lowers the black height by one and may leave
-- an infraction. Each function takes the parts of the node it deletes from.
delRed   : ∀ {l u n} → Nat → (y : Nat) → RB l (# y) black n → RB (# y) u black n → Some l u n
delBlack : ∀ {l u c d n} → Nat → (y : Nat) → RB l (# y) c n → RB (# y) u d n → Almost l u n

delRedˡ : ∀ {l u n} → Nat → (y : Nat) → RB l (# y) black n → RB (# y) u black n → Some l u n
delRedˡ x y (leaf p)      b = some (red y (leaf p) b)
delRedˡ x y (black z a c) b = balleftᴮ y (delBlack x z a c) b

delRedʳ : ∀ {l u n} → Nat → (y : Nat) → RB l (# y) black n → RB (# y) u black n → Some l u n
delRedʳ x y a (leaf p)      = some (red y a (leaf p))
delRedʳ x y a (black z b c) = balrightᴮ y a (delBlack x z b c)

delBlackˡ : ∀ {l u c d n} → Nat → (y : Nat) → RB l (# y) c n → RB (# y) u d n → Almost l u n
delBlackˡ x y (leaf p)      b = infraction y (leaf p) b
delBlackˡ x y (red z a c)   b = redˡ y (delRed x z a c) b
delBlackˡ x y (black z a c) b = balleft y (delBlack x z a c) b

delBlackʳ : ∀ {l u c d n} → Nat → (y : Nat) → RB l (# y) c n → RB (# y) u d n → Almost l u n
delBlackʳ x y a (leaf p)      = infraction y a (leaf p)
delBlackʳ x y a (red z b c)   = redʳ y a (delRed x z b c)
delBlackʳ x y a (black z b c) = balright y a (delBlack x z b c)

delRed x y a b with tri x y
... | lt _ = delRedˡ x y a b
... | eq _ = appᴮ a b
... | gt _ = delRedʳ x y a b

delBlack x y a b with tri x y
... | lt _ = delBlackˡ x y a b
... | eq _ = app a b
... | gt _ = delBlackʳ x y a b

------------------------------------------------------------------------
-- Red-black trees: a black root, keys unbounded

record Tree : Set where
  constructor tree
  field
    {blackHeight} : Nat
    root          : RB -∞ +∞ black blackHeight

-- Painting the root black repairs an infraction there.
blacken : ∀ {n} → Almost -∞ +∞ n → Tree
blacken (fine (leaf p))        = tree (leaf p)
blacken (fine (red x a b))     = tree (black x a b)
blacken (fine (black x a b))   = tree (black x a b)
blacken (infraction x a b)     = tree (black x a b)

empty : Tree
empty = tree (leaf -∞<+∞)

insert : Nat → Tree → Tree
insert x (tree t) = blacken (ins x -∞<# #<+∞ t)

delete : Nat → Tree → Tree
delete x (tree (leaf p))      = tree (leaf p)
delete x (tree (black y a b)) = blacken (delBlack x y a b)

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
-- Functional correctness: the keys in order, against sorted lists

-- In-order traversal, through an accumulator. Rotations rearrange a tree
-- without changing this list, so most of the lemmas below hold by
-- computation.
flatten : ∀ {l u c n} → RB l u c n → List Nat → List Nat
flatten (leaf _)      acc = acc
flatten (red x a b)   acc = flatten a (x ∷ flatten b acc)
flatten (black x a b) acc = flatten a (x ∷ flatten b acc)

flattenS : ∀ {l u n} → Some l u n → List Nat → List Nat
flattenS (some t) acc = flatten t acc

flattenA : ∀ {l u n} → Almost l u n → List Nat → List Nat
flattenA (fine t)           acc = flatten t acc
flattenA (infraction x a b) acc = flatten a (x ∷ flatten b acc)

toList : Tree → List Nat
toList (tree t) = flatten t []

-- The model: insertion into and deletion from a sorted list.
insertL : Nat → List Nat → List Nat
insertL x []       = x ∷ []
insertL x (k ∷ ks) with tri x k
... | lt _ = x ∷ k ∷ ks
... | eq _ = k ∷ ks
... | gt _ = k ∷ insertL x ks

deleteL : Nat → List Nat → List Nat
deleteL x []       = []
deleteL x (k ∷ ks) with tri x k
... | lt _ = k ∷ ks
... | eq _ = ks
... | gt _ = k ∷ deleteL x ks

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Fits x acc: the list that follows a subtree starts above x.
data Fits (x : Nat) : List Nat → Set where
  nil  : Fits x []
  cons : ∀ {k ks} → x < k → Fits x (k ∷ ks)

insertL-fits : ∀ {x acc} → Fits x acc → insertL x acc ≡ x ∷ acc
insertL-fits nil = refl
insertL-fits {x} (cons {k} x<k) with tri x k
... | lt _    = refl
... | eq refl = ⊥-elim (<-irrefl x<k)
... | gt k<x  = ⊥-elim (<-irrefl (<-trans x<k k<x))

deleteL-fits : ∀ {x acc} → Fits x acc → deleteL x acc ≡ acc
deleteL-fits nil = refl
deleteL-fits {x} (cons {k} x<k) with tri x k
... | lt _    = refl
... | eq refl = ⊥-elim (<-irrefl x<k)
... | gt k<x  = ⊥-elim (<-irrefl (<-trans x<k k<x))

insertL-past : ∀ {x k ks} → k < x → insertL x (k ∷ ks) ≡ k ∷ insertL x ks
insertL-past {x} {k} k<x with tri x k
... | lt x<k  = ⊥-elim (<-irrefl (<-trans x<k k<x))
... | eq refl = ⊥-elim (<-irrefl k<x)
... | gt _    = refl

deleteL-past : ∀ {x k ks} → k < x → deleteL x (k ∷ ks) ≡ k ∷ deleteL x ks
deleteL-past {x} {k} k<x with tri x k
... | lt x<k  = ⊥-elim (<-irrefl (<-trans x<k k<x))
... | eq refl = ⊥-elim (<-irrefl k<x)
... | gt _    = refl

insertL-here : ∀ {x ks} → insertL x (x ∷ ks) ≡ x ∷ ks
insertL-here {x} with tri x x
... | lt x<x = ⊥-elim (<-irrefl x<x)
... | eq _   = refl
... | gt x<x = ⊥-elim (<-irrefl x<x)

deleteL-here : ∀ {x ks} → deleteL x (x ∷ ks) ≡ ks
deleteL-here {x} with tri x x
... | lt x<x = ⊥-elim (<-irrefl x<x)
... | eq _   = refl
... | gt x<x = ⊥-elim (<-irrefl x<x)

-- A list operation that passes over keys below x passes over a whole
-- subtree whose keys lie below x.
skip : ∀ {x l u c n} (g : List Nat → List Nat) →
       (∀ {k ks} → k < x → g (k ∷ ks) ≡ k ∷ g ks) →
       (t : RB l u c n) → (∀ {k} → k ∈ t → k < x) →
       ∀ acc → g (flatten t acc) ≡ flatten t (g acc)
skip g past (leaf _) below acc = refl
skip g past (red y a b) below acc =
  trans (skip g past a (λ m → below (red-left m)) (y ∷ flatten b acc))
  (trans (cong (flatten a) (past (below red-here)))
         (cong (λ r → flatten a (y ∷ r)) (skip g past b (λ m → below (red-right m)) acc)))
skip g past (black y a b) below acc =
  trans (skip g past a (λ m → below (black-left m)) (y ∷ flatten b acc))
  (trans (cong (flatten a) (past (below black-here)))
         (cong (λ r → flatten a (y ∷ r)) (skip g past b (λ m → below (black-right m)) acc)))

-- Every key of a tree bounded above by # y lies below y.
under : ∀ {x y l c n} {t : RB l (# y) c n} → x ∈ t → x < y
under m = below (upper m)

-- Rebalancing keeps the order of the keys.
forget-flat : ∀ {l u n} (s : Some l u n) acc → flattenA (forget s) acc ≡ flattenS s acc
forget-flat (some t) acc = refl

redˡ-flat : ∀ {l u c n} y (s : Some l (# y) n) (b : RB (# y) u c n) acc →
            flattenA (redˡ y s b) acc ≡ flattenS s (y ∷ flatten b acc)
redˡ-flat y (some a) b acc = refl

redʳ-flat : ∀ {l u c n} y (a : RB l (# y) c n) (s : Some (# y) u n) acc →
            flattenA (redʳ y a s) acc ≡ flatten a (y ∷ flattenS s acc)
redʳ-flat y a (some b) acc = refl

balanceˡ-flat : ∀ {l u c n} y (a : Almost l (# y) n) (r : RB (# y) u c n) acc →
                flattenS (balanceˡ y a r) acc ≡ flattenA a (y ∷ flatten r acc)
balanceˡ-flat y (fine a) r acc = refl
balanceˡ-flat z (infraction y (red x a b) c) d acc = refl
balanceˡ-flat z (infraction x (leaf p) (red y b c)) d acc = refl
balanceˡ-flat z (infraction x (black w a₁ a₂) (red y b c)) d acc = refl
balanceˡ-flat y (infraction x (leaf p) (leaf q)) r acc = refl
balanceˡ-flat y (infraction x (black w a₁ a₂) (black v b₁ b₂)) r acc = refl

balanceʳ-flat : ∀ {l u c n} y (l′ : RB l (# y) c n) (a : Almost (# y) u n) acc →
                flattenS (balanceʳ y l′ a) acc ≡ flatten l′ (y ∷ flattenA a acc)
balanceʳ-flat y l (fine r) acc = refl
balanceʳ-flat x a (infraction z (red y b c) d) acc = refl
balanceʳ-flat x a (infraction y (leaf p) (red z c d)) acc = refl
balanceʳ-flat x a (infraction y (black w b₁ b₂) (red z c d)) acc = refl
balanceʳ-flat y l (infraction x (leaf p) (leaf q)) acc = refl
balanceʳ-flat y l (infraction x (black w a₁ a₂) (black v b₁ b₂)) acc = refl

balleftᴮ-flat : ∀ {l u n} y (a : Almost l (# y) n) (r : RB (# y) u black (suc n)) acc →
                flattenS (balleftᴮ y a r) acc ≡ flattenA a (y ∷ flatten r acc)
balleftᴮ-flat y (infraction x a b) c acc = refl
balleftᴮ-flat y (fine (red x a b)) c acc = refl
balleftᴮ-flat y (fine (leaf p)) (black z b c) acc = balanceʳ-flat y (leaf p) (infraction z b c) acc
balleftᴮ-flat y (fine (black x a₁ a₂)) (black z b c) acc =
  balanceʳ-flat y (black x a₁ a₂) (infraction z b c) acc

balleft-flat : ∀ {l u c n} y (a : Almost l (# y) n) (r : RB (# y) u c (suc n)) acc →
               flattenA (balleft y a r) acc ≡ flattenA a (y ∷ flatten r acc)
balleft-flat y (infraction x a b) c acc = refl
balleft-flat y (fine (red x a b)) c acc = refl
balleft-flat y (fine (leaf p)) (black z b c) acc =
  trans (forget-flat (balleftᴮ y (fine (leaf p)) (black z b c)) acc)
        (balleftᴮ-flat y (fine (leaf p)) (black z b c) acc)
balleft-flat y (fine (black x a₁ a₂)) (black z b c) acc =
  trans (forget-flat (balleftᴮ y (fine (black x a₁ a₂)) (black z b c)) acc)
        (balleftᴮ-flat y (fine (black x a₁ a₂)) (black z b c) acc)
balleft-flat y (fine (leaf p)) (red z (black w b c) (black v d e)) acc =
  trans (redʳ-flat w (black y (leaf p) b) (balanceʳ z c (infraction v d e)) acc)
        (cong (λ r → y ∷ flatten b (w ∷ r)) (balanceʳ-flat z c (infraction v d e) acc))
balleft-flat y (fine (black x a₁ a₂)) (red z (black w b c) (black v d e)) acc =
  trans (redʳ-flat w (black y (black x a₁ a₂) b) (balanceʳ z c (infraction v d e)) acc)
        (cong (λ r → flatten (black x a₁ a₂) (y ∷ flatten b (w ∷ r)))
              (balanceʳ-flat z c (infraction v d e) acc))

balrightᴮ-flat : ∀ {l u n} y (l′ : RB l (# y) black (suc n)) (a : Almost (# y) u n) acc →
                 flattenS (balrightᴮ y l′ a) acc ≡ flatten l′ (y ∷ flattenA a acc)
balrightᴮ-flat y a (infraction z b c) acc = refl
balrightᴮ-flat y a (fine (red z b c)) acc = refl
balrightᴮ-flat y (black x a b) (fine (leaf p)) acc = balanceˡ-flat y (infraction x a b) (leaf p) acc
balrightᴮ-flat y (black x a b) (fine (black z c₁ c₂)) acc =
  balanceˡ-flat y (infraction x a b) (black z c₁ c₂) acc

balright-flat : ∀ {l u c n} y (l′ : RB l (# y) c (suc n)) (a : Almost (# y) u n) acc →
                flattenA (balright y l′ a) acc ≡ flatten l′ (y ∷ flattenA a acc)
balright-flat y a (infraction z b c) acc = refl
balright-flat y a (fine (red z b c)) acc = refl
balright-flat y (black x a b) (fine (leaf p)) acc =
  trans (forget-flat (balrightᴮ y (black x a b) (fine (leaf p))) acc)
        (balrightᴮ-flat y (black x a b) (fine (leaf p)) acc)
balright-flat y (black x a b) (fine (black z c₁ c₂)) acc =
  trans (forget-flat (balrightᴮ y (black x a b) (fine (black z c₁ c₂))) acc)
        (balrightᴮ-flat y (black x a b) (fine (black z c₁ c₂)) acc)
balright-flat y (red x (black v a b) (black w c d)) (fine (leaf p)) acc =
  trans (redˡ-flat w (balanceˡ x (infraction v a b) c) (black y d (leaf p)) acc)
        (balanceˡ-flat x (infraction v a b) c (w ∷ flatten d (y ∷ acc)))
balright-flat y (red x (black v a b) (black w c d)) (fine (black z e₁ e₂)) acc =
  trans (redˡ-flat w (balanceˡ x (infraction v a b) c) (black y d (black z e₁ e₂)) acc)
        (balanceˡ-flat x (infraction v a b) c (w ∷ flatten d (y ∷ flatten (black z e₁ e₂) acc)))

-- Insertion inserts into the list of keys.
insᴮ-flat : ∀ {l u n} x (lx : l <ᴮ # x) (xu : # x <ᴮ u) (t : RB l u black n) {acc} →
            Fits x acc → insertL x (flatten t acc) ≡ flattenS (insᴮ x lx xu t) acc
ins-flat  : ∀ {l u c n} x (lx : l <ᴮ # x) (xu : # x <ᴮ u) (t : RB l u c n) {acc} →
            Fits x acc → insertL x (flatten t acc) ≡ flattenA (ins x lx xu t) acc

insᴮ-flat x lx xu (leaf _) f = insertL-fits f
insᴮ-flat x lx xu (black y a b) {acc} f with tri x y
... | lt x<y = trans (ins-flat x lx (#<# x<y) a (cons x<y))
                     (sym (balanceˡ-flat y (ins x lx (#<# x<y) a) b acc))
... | eq refl = trans (skip (insertL x) insertL-past a under (x ∷ flatten b acc))
                      (cong (flatten a) insertL-here)
... | gt y<x =
  trans (skip (insertL x) insertL-past a (λ m → <-trans (under m) y<x) (y ∷ flatten b acc))
  (trans (cong (flatten a) (insertL-past y<x))
  (trans (cong (λ r → flatten a (y ∷ r)) (ins-flat x (#<# y<x) xu b f))
         (sym (balanceʳ-flat y a (ins x (#<# y<x) xu b) acc))))

ins-flat x lx xu (leaf p) f = insᴮ-flat x lx xu (leaf p) f
ins-flat x lx xu (black y a b) {acc} f =
  trans (insᴮ-flat x lx xu (black y a b) f) (sym (forget-flat (insᴮ x lx xu (black y a b)) acc))
ins-flat x lx xu (red y a b) {acc} f with tri x y
... | lt x<y = trans (insᴮ-flat x lx (#<# x<y) a (cons x<y))
                     (sym (redˡ-flat y (insᴮ x lx (#<# x<y) a) b acc))
... | eq refl = trans (skip (insertL x) insertL-past a under (x ∷ flatten b acc))
                      (cong (flatten a) insertL-here)
... | gt y<x =
  trans (skip (insertL x) insertL-past a (λ m → <-trans (under m) y<x) (y ∷ flatten b acc))
  (trans (cong (flatten a) (insertL-past y<x))
  (trans (cong (λ r → flatten a (y ∷ r)) (insᴮ-flat x (#<# y<x) xu b f))
         (sym (redʳ-flat y a (insᴮ x (#<# y<x) xu b) acc))))

-- Joining two subtrees concatenates their keys.
appᴮ-flat : ∀ {l m u n} (a : RB l m black n) (b : RB m u black n) acc →
            flattenS (appᴮ a b) acc ≡ flatten a (flatten b acc)
app-flat  : ∀ {l m u c d n} (a : RB l m c n) (b : RB m u d n) acc →
            flattenA (app a b) acc ≡ flatten a (flatten b acc)

appᴮ-flat (leaf p) (leaf q) acc = refl
appᴮ-flat (black x a b) (black y c d) acc with app b c | app-flat b c (y ∷ flatten d acc)
... | infraction z b′ c′ | e = cong (λ r → flatten a (x ∷ r)) e
... | fine (red z b′ c′) | e = cong (λ r → flatten a (x ∷ r)) e
... | fine (leaf p)        | e =
  trans (balleftᴮ-flat x (fine a) (black y (leaf p) d) acc) (cong (λ r → flatten a (x ∷ r)) e)
... | fine (black z b′ c′) | e =
  trans (balleftᴮ-flat x (fine a) (black y (black z b′ c′) d) acc) (cong (λ r → flatten a (x ∷ r)) e)

app-flat (red x a b) (red y c d) acc with appᴮ b c | appᴮ-flat b c (y ∷ flatten d acc)
... | some (red z b′ c′)   | e = cong (λ r → flatten a (x ∷ r)) e
... | some (leaf p)        | e = cong (λ r → flatten a (x ∷ r)) e
... | some (black z b′ c′) | e = cong (λ r → flatten a (x ∷ r)) e
app-flat (red x a b) (leaf q) acc =
  trans (redʳ-flat x a (appᴮ b (leaf q)) acc) (cong (λ r → flatten a (x ∷ r)) (appᴮ-flat b (leaf q) acc))
app-flat (red x a b) (black y c d) acc =
  trans (redʳ-flat x a (appᴮ b (black y c d)) acc)
        (cong (λ r → flatten a (x ∷ r)) (appᴮ-flat b (black y c d) acc))
app-flat (leaf p) (red y c d) acc =
  trans (redˡ-flat y (appᴮ (leaf p) c) d acc) (appᴮ-flat (leaf p) c (y ∷ flatten d acc))
app-flat (black x a b) (red y c d) acc =
  trans (redˡ-flat y (appᴮ (black x a b) c) d acc) (appᴮ-flat (black x a b) c (y ∷ flatten d acc))
app-flat (leaf p) (leaf q) acc = refl
app-flat (black x a b) (black y c d) acc =
  trans (forget-flat (appᴮ (black x a b) (black y c d)) acc) (appᴮ-flat (black x a b) (black y c d) acc)

-- Deletion deletes from the list of keys. Each lemma speaks about the
-- node whose parts the corresponding function takes.
delRed-flat   : ∀ {l u n} x y (a : RB l (# y) black n) (b : RB (# y) u black n) {acc} →
                Fits x acc → deleteL x (flatten a (y ∷ flatten b acc)) ≡ flattenS (delRed x y a b) acc
delBlack-flat : ∀ {l u c d n} x y (a : RB l (# y) c n) (b : RB (# y) u d n) {acc} →
                Fits x acc → deleteL x (flatten a (y ∷ flatten b acc)) ≡ flattenA (delBlack x y a b) acc

-- Passing a left subtree and its parent's key, both below x.
pass : ∀ {x y l c n} (a : RB l (# y) c n) → y < x → ∀ rest →
       deleteL x (flatten a (y ∷ rest)) ≡ flatten a (y ∷ deleteL x rest)
pass {x} a y<x rest =
  trans (skip (deleteL x) deleteL-past a (λ m → <-trans (under m) y<x) (_ ∷ rest))
        (cong (flatten a) (deleteL-past y<x))

delRed-flat x y a b {acc} f with tri x y
delRed-flat x y (leaf p) b f      | lt x<y = deleteL-fits (cons x<y)
delRed-flat x y (black z a c) b {acc} f | lt x<y =
  trans (delBlack-flat x z a c (cons x<y)) (sym (balleftᴮ-flat y (delBlack x z a c) b acc))
delRed-flat x y a b {acc} f | eq refl =
  trans (skip (deleteL x) deleteL-past a under (x ∷ flatten b acc))
  (trans (cong (flatten a) deleteL-here) (sym (appᴮ-flat a b acc)))
delRed-flat x y a (leaf p) {acc} f | gt y<x =
  trans (pass a y<x acc) (cong (λ r → flatten a (y ∷ r)) (deleteL-fits f))
delRed-flat x y a (black z b c) {acc} f | gt y<x =
  trans (pass a y<x (flatten b (z ∷ flatten c acc)))
  (trans (cong (λ r → flatten a (y ∷ r)) (delBlack-flat x z b c f))
         (sym (balrightᴮ-flat y a (delBlack x z b c) acc)))

delBlack-flat x y a b {acc} f with tri x y
delBlack-flat x y (leaf p) b f | lt x<y = deleteL-fits (cons x<y)
delBlack-flat x y (red z a c) b {acc} f | lt x<y =
  trans (delRed-flat x z a c (cons x<y)) (sym (redˡ-flat y (delRed x z a c) b acc))
delBlack-flat x y (black z a c) b {acc} f | lt x<y =
  trans (delBlack-flat x z a c (cons x<y)) (sym (balleft-flat y (delBlack x z a c) b acc))
delBlack-flat x y a b {acc} f | eq refl =
  trans (skip (deleteL x) deleteL-past a under (x ∷ flatten b acc))
  (trans (cong (flatten a) deleteL-here) (sym (app-flat a b acc)))
delBlack-flat x y a (leaf p) {acc} f | gt y<x =
  trans (pass a y<x acc) (cong (λ r → flatten a (y ∷ r)) (deleteL-fits f))
delBlack-flat x y a (red z b c) {acc} f | gt y<x =
  trans (pass a y<x (flatten b (z ∷ flatten c acc)))
  (trans (cong (λ r → flatten a (y ∷ r)) (delRed-flat x z b c f))
         (sym (redʳ-flat y a (delRed x z b c) acc)))
delBlack-flat x y a (black z b c) {acc} f | gt y<x =
  trans (pass a y<x (flatten b (z ∷ flatten c acc)))
  (trans (cong (λ r → flatten a (y ∷ r)) (delBlack-flat x z b c f))
         (sym (balright-flat y a (delBlack x z b c) acc)))

blacken-flat : ∀ {n} (a : Almost -∞ +∞ n) → toList (blacken a) ≡ flattenA a []
blacken-flat (fine (leaf p))      = refl
blacken-flat (fine (red x a b))   = refl
blacken-flat (fine (black x a b)) = refl
blacken-flat (infraction x a b)   = refl

-- The main theorems: on the sorted list of keys, insert and delete act
-- as insertion into and deletion from a sorted list.
insert-correct : ∀ x t → toList (insert x t) ≡ insertL x (toList t)
insert-correct x (tree t) =
  trans (blacken-flat (ins x -∞<# #<+∞ t)) (sym (ins-flat x -∞<# #<+∞ t nil))

delete-correct : ∀ x t → toList (delete x t) ≡ deleteL x (toList t)
delete-correct x (tree (leaf p))      = refl
delete-correct x (tree (black y a b)) =
  trans (blacken-flat (delBlack x y a b)) (sym (delBlack-flat x y a b nil))

------------------------------------------------------------------------
-- Examples

fromList : List Nat → Tree
fromList []       = empty
fromList (x ∷ xs) = insert x (fromList xs)

contains : Nat → Tree → Bool
contains x (tree t) = member x t

ten : Tree
ten = fromList (10 ∷ 9 ∷ 8 ∷ 7 ∷ 6 ∷ 5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ [])

ten-sorted : toList ten ≡ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ []
ten-sorted = refl

ten-height : Tree.blackHeight ten ≡ 3
ten-height = refl

-- Deleting the root, a leaf and a missing key.
pruned : Tree
pruned = delete 11 (delete 1 (delete 4 ten))

pruned-sorted : toList pruned ≡ 2 ∷ 3 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ []
pruned-sorted = refl

pruned-misses : contains 4 pruned ≡ false
pruned-misses = refl

-- Deleting everything gives back the empty tree.
emptied : toList (delete 2 (delete 3 (delete 1 (fromList (1 ∷ 2 ∷ 3 ∷ []))))) ≡ []
emptied = refl
