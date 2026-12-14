module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- AVL trees: every node records how the heights of its subtrees relate.
-- `l ∼ r ⊔ m` says the heights l and r differ by at most one and m is the
-- larger of them.
data _∼_⊔_ : Nat → Nat → Nat → Set where
  ∼+ : ∀ {n} → n ∼ suc n ⊔ suc n   -- right subtree one taller
  ∼0 : ∀ {n} → n ∼ n ⊔ n           -- equal heights
  ∼- : ∀ {n} → suc n ∼ n ⊔ suc n   -- left subtree one taller

-- The tree type is indexed by its height, so every value is balanced.
data AVL : Nat → Set where
  leaf : AVL zero
  node : ∀ {l r m} → AVL l → Nat → AVL r → l ∼ r ⊔ m → AVL (suc m)

-- Insertion either keeps the height or grows it by one.
data Ins (h : Nat) : Set where
  same : AVL h       → Ins h
  grew : AVL (suc h) → Ins h

-- Balances of the two halves after a double rotation.
max∼ : ∀ {i j m} → i ∼ j ⊔ m → m ∼ i ⊔ m
max∼ ∼+ = ∼-
max∼ ∼0 = ∼0
max∼ ∼- = ∼0

∼max : ∀ {i j m} → i ∼ j ⊔ m → j ∼ m ⊔ m
∼max ∼+ = ∼0
∼max ∼0 = ∼0
∼max ∼- = ∼+

-- Rebuild a node whose left subtree may have grown.
joinˡ : ∀ {l r m} → Ins l → Nat → AVL r → l ∼ r ⊔ m → Ins (suc m)
joinˡ (same t) x r b  = same (node t x r b)
joinˡ (grew t) x r ∼+ = same (node t x r ∼0)
joinˡ (grew t) x r ∼0 = grew (node t x r ∼-)
joinˡ (grew (node a y c ∼-)) x r ∼- = same (node a y (node c x r ∼0) ∼0)
joinˡ (grew (node a y c ∼0)) x r ∼- = grew (node a y (node c x r ∼-) ∼+)
joinˡ (grew (node a y (node c z d b) ∼+)) x r ∼- =
  same (node (node a y c (max∼ b)) z (node d x r (∼max b)) ∼0)

-- The mirror image, for a right subtree that may have grown.
joinʳ : ∀ {l r m} → AVL l → Nat → Ins r → l ∼ r ⊔ m → Ins (suc m)
joinʳ l x (same t) b  = same (node l x t b)
joinʳ l x (grew t) ∼- = same (node l x t ∼0)
joinʳ l x (grew t) ∼0 = grew (node l x t ∼+)
joinʳ l x (grew (node c y a ∼+)) ∼+ = same (node (node l x c ∼0) y a ∼0)
joinʳ l x (grew (node c y a ∼0)) ∼+ = grew (node (node l x c ∼+) y a ∼-)
joinʳ l x (grew (node (node d z c b) y a ∼-)) ∼+ =
  same (node (node l x d (max∼ b)) z (node c y a (∼max b)) ∼0)

-- The result type alone proves that insertion keeps the tree balanced.
insert : ∀ {h} → Nat → AVL h → Ins h
insert x leaf = grew (node leaf x leaf ∼0)
insert x (node l y r b) with x < y | y < x
... | true  | _     = joinˡ (insert x l) y r b
... | false | true  = joinʳ l y (insert x r) b
... | false | false = same (node l y r b)

-- A tree of some height.
record Tree : Set where
  constructor tree
  field
    {height} : Nat
    root     : AVL height

add : Nat → Tree → Tree
add x (tree t) with insert x t
... | same t′ = tree t′
... | grew t′ = tree t′

fromList : List Nat → Tree
fromList []       = tree leaf
fromList (x ∷ xs) = add x (fromList xs)

_++_ : List Nat → List Nat → List Nat
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

toList : ∀ {h} → AVL h → List Nat
toList leaf           = []
toList (node l x r _) = toList l ++ (x ∷ toList r)

-- Heights of siblings differ by at most one.
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-suc : ∀ {n} → n ≤ suc n
≤-suc {zero}  = z≤n
≤-suc {suc n} = s≤s ≤-suc

within-oneˡ : ∀ {l r m} → l ∼ r ⊔ m → m ≤ suc l
within-oneˡ ∼+ = ≤-refl
within-oneˡ ∼0 = ≤-suc
within-oneˡ ∼- = ≤-suc

within-oneʳ : ∀ {l r m} → l ∼ r ⊔ m → m ≤ suc r
within-oneʳ ∼+ = ≤-suc
within-oneʳ ∼0 = ≤-suc
within-oneʳ ∼- = ≤-refl

-- Inserting 1 … 7 in ascending order, the worst case for an unbalanced
-- tree, still gives the perfect tree of height 3.
ascending : Tree
ascending = fromList (7 ∷ 6 ∷ 5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ [])

height-3 : Tree.height ascending ≡ 3
height-3 = refl

in-order : toList (Tree.root ascending) ≡ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []
in-order = refl

-- Inserting 1, 3, then 2 needs a double rotation.
zigzag : toList (Tree.root (fromList (2 ∷ 3 ∷ 1 ∷ []))) ≡ 1 ∷ 2 ∷ 3 ∷ []
zigzag = refl

zigzag-height : Tree.height (fromList (2 ∷ 3 ∷ 1 ∷ [])) ≡ 2
zigzag-height = refl
