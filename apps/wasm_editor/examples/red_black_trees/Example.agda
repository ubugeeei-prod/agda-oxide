module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Colour : Set where
  red black : Colour

-- A red-black tree indexed by its root colour and its black height.
-- Red nodes have black children, and both subtrees of any node have the
-- same black height.
data RB : Colour → Nat → Set where
  leaf  : RB black zero
  red   : ∀ {n} → RB black n → Nat → RB black n → RB red n
  black : ∀ {c d n} → RB c n → Nat → RB d n → RB black (suc n)

-- A tree of black height n with some root colour.
data Some (n : Nat) : Set where
  some : ∀ {c} → RB c n → Some n

-- Insertion below the root may leave a red node with a red child.
data Almost (n : Nat) : Set where
  fine       : ∀ {c} → RB c n → Almost n
  infraction : ∀ {c d} → RB c n → Nat → RB d n → Almost n

-- Okasaki's balance: a black node over an infraction becomes a red node
-- over two black ones. The black height is unchanged.
balanceˡ : ∀ {c n} → Almost n → Nat → RB c n → Some (suc n)
balanceˡ (fine l) y r = some (black l y r)
balanceˡ (infraction (red a x b) y c) z d = some (red (black a x b) y (black c z d))
balanceˡ (infraction a x (red b y c)) z d = some (red (black a x b) y (black c z d))
balanceˡ (infraction {black} {black} a x b) y r = some (black (red a x b) y r)

balanceʳ : ∀ {c n} → RB c n → Nat → Almost n → Some (suc n)
balanceʳ l y (fine r) = some (black l y r)
balanceʳ a x (infraction (red b y c) z d) = some (red (black a x b) y (black c z d))
balanceʳ a x (infraction b y (red c z d)) = some (red (black a x b) y (black c z d))
balanceʳ l y (infraction {black} {black} a x b) = some (black l y (red a x b))

-- A red node over a reinserted child, whatever its colour.
infractionˡ : ∀ {n} → Some n → Nat → RB black n → Almost n
infractionˡ (some a) y b = infraction a y b

infractionʳ : ∀ {n} → RB black n → Nat → Some n → Almost n
infractionʳ a y (some b) = infraction a y b

-- Inserting into a black tree gives a valid tree; into any tree, at worst
-- an infraction at the root.
insᴮ : ∀ {n} → Nat → RB black n → Some n
ins  : ∀ {c n} → Nat → RB c n → Almost n

insᴮ x leaf = some (red leaf x leaf)
insᴮ x (black l y r) with x < y | y < x
... | true  | _     = balanceˡ (ins x l) y r
... | false | true  = balanceʳ l y (ins x r)
... | false | false = some (black l y r)

ins x leaf = fine (red leaf x leaf)
ins x (red l y r) with x < y | y < x
... | true  | _     = infractionˡ (insᴮ x l) y r
... | false | true  = infractionʳ l y (insᴮ x r)
... | false | false = fine (red l y r)
ins x (black l y r) with insᴮ x (black l y r)
... | some t = fine t

-- A red-black tree has a black root.
record Tree : Set where
  constructor tree
  field
    {blackHeight} : Nat
    root          : RB black blackHeight

blacken : ∀ {n} → Almost n → Tree
blacken (fine leaf)           = tree leaf
blacken (fine (red l x r))    = tree (black l x r)
blacken (fine (black l x r))  = tree (black l x r)
blacken (infraction l x r)    = tree (black l x r)

insert : Nat → Tree → Tree
insert x (tree t) = blacken (ins x t)

-- The longest path is at most twice the black height, plus one red node.
_⊔_ : Nat → Nat → Nat
zero  ⊔ n     = n
suc m ⊔ zero  = suc m
suc m ⊔ suc n = suc (m ⊔ n)

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

⊔-lub : ∀ {a b c} → a ≤ c → b ≤ c → (a ⊔ b) ≤ c
⊔-lub z≤n     q       = q
⊔-lub (s≤s p) z≤n     = s≤s p
⊔-lub (s≤s p) (s≤s q) = s≤s (⊔-lub p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

depth : ∀ {c n} → RB c n → Nat
depth leaf          = zero
depth (red l _ r)   = suc (depth l ⊔ depth r)
depth (black l _ r) = suc (depth l ⊔ depth r)

-- Paths below a black root hold at most n red nodes, below a red root n + 1.
depth-black : ∀ {n} (t : RB black n) → depth t ≤ (n + n)
depth-red   : ∀ {n} (t : RB red n)   → depth t ≤ suc (n + n)

depth-any : ∀ {c n} (t : RB c n) → depth t ≤ suc (n + n)
depth-any {red}   t = depth-red t
depth-any {black} t = ≤-step (depth-black t)

depth-black leaf                = z≤n
depth-black (black {n = n} l y r) =
  subst (λ k → depth (black l y r) ≤ suc k) (sym (+-suc n n))
    (s≤s (⊔-lub (depth-any l) (depth-any r)))
depth-red (red l _ r) = s≤s (⊔-lub (depth-black l) (depth-black r))

fromList : List Nat → Tree
fromList []       = tree leaf
fromList (x ∷ xs) = insert x (fromList xs)

-- Ten ascending keys: black height 3, so no path is longer than 6.
ascending : Tree
ascending = fromList (10 ∷ 9 ∷ 8 ∷ 7 ∷ 6 ∷ 5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ [])

blackHeight-3 : Tree.blackHeight ascending ≡ 3
blackHeight-3 = refl

depth-5 : depth (Tree.root ascending) ≡ 5
depth-5 = refl
