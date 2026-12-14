module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Binary trees with labels on the nodes.
data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

-- Mirroring swaps every pair of subtrees.
mirror : ∀ {A} → Tree A → Tree A
mirror leaf         = leaf
mirror (node l x r) = node (mirror r) x (mirror l)

-- Mirroring twice gives the tree back.
mirror-involutive : ∀ {A} (t : Tree A) → mirror (mirror t) ≡ t
mirror-involutive leaf         = refl
mirror-involutive (node l x r) =
  cong₂ (λ l′ r′ → node l′ x r′) (mirror-involutive l) (mirror-involutive r)

size : ∀ {A} → Tree A → Nat
size leaf         = zero
size (node l x r) = suc (size l + size r)

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

-- Mirroring keeps the number of nodes, by commutativity of addition.
size-mirror : ∀ {A} (t : Tree A) → size (mirror t) ≡ size t
size-mirror leaf         = refl
size-mirror (node l x r) =
  cong suc (trans (cong₂ _+_ (size-mirror r) (size-mirror l)) (+-comm (size r) (size l)))

_⊔_ : Nat → Nat → Nat
zero  ⊔ n     = n
suc m ⊔ zero  = suc m
suc m ⊔ suc n = suc (m ⊔ n)

⊔-comm : ∀ m n → m ⊔ n ≡ n ⊔ m
⊔-comm zero    zero    = refl
⊔-comm zero    (suc n) = refl
⊔-comm (suc m) zero    = refl
⊔-comm (suc m) (suc n) = cong suc (⊔-comm m n)

height : ∀ {A} → Tree A → Nat
height leaf         = zero
height (node l x r) = suc (height l ⊔ height r)

height-mirror : ∀ {A} (t : Tree A) → height (mirror t) ≡ height t
height-mirror leaf         = refl
height-mirror (node l x r) =
  cong suc (trans (cong₂ _⊔_ (height-mirror r) (height-mirror l)) (⊔-comm (height r) (height l)))

-- In-order traversal.
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : ∀ {A : Set} → List A → Nat
length []       = zero
length (x ∷ xs) = suc (length xs)

length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

toList : ∀ {A} → Tree A → List A
toList leaf         = []
toList (node l x r) = toList l ++ (x ∷ toList r)

-- The traversal visits every node exactly once.
length-toList : ∀ {A} (t : Tree A) → length (toList t) ≡ size t
length-toList leaf         = refl
length-toList (node l x r) =
  trans (length-++ (toList l) (x ∷ toList r))
    (trans (cong₂ _+_ (length-toList l) (cong suc (length-toList r)))
      (+-suc (size l) (size r)))

-- The full tree of depth n, labelled with its depth.
full : Nat → Tree Nat
full zero    = leaf
full (suc n) = node (full n) n (full n)

-- A full tree of depth n has 2ⁿ − 1 nodes: size (full n) + 1 ≡ 2ⁿ.
_^_ : Nat → Nat → Nat
m ^ zero  = 1
m ^ suc n = m * (m ^ n)

size-full : ∀ n → suc (size (full n)) ≡ 2 ^ n
size-full zero    = refl
size-full (suc n) =
  trans (cong suc (sym (+-suc (size (full n)) (size (full n)))))
    (trans (cong₂ _+_ (size-full n) (size-full n))
      (cong (λ k → 2 ^ n + k) (sym (+-identityʳ (2 ^ n)))))

height-full : ∀ n → height (full n) ≡ n
height-full zero    = refl
height-full (suc n) = cong suc (trans (cong₂ _⊔_ (height-full n) (height-full n)) (⊔-idem n))
  where
  ⊔-idem : ∀ m → m ⊔ m ≡ m
  ⊔-idem zero    = refl
  ⊔-idem (suc m) = cong suc (⊔-idem m)

example : toList (mirror (full 3)) ≡ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ []
example = refl
