module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Structural induction follows the constructors of a datatype: a proof
-- for x ∷ xs may use the proof for xs, and a proof for a node may use the
-- proofs for both subtrees. Mathematical induction is the special case of
-- the naturals. Well-founded induction instead allows any smaller value,
-- not just an immediate part.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

-- Lists: the right fold replaces [] and _∷_.
foldr : ∀ {A B : Set} → (A → B → B) → B → List A → B
foldr f e []       = e
foldr f e (x ∷ xs) = f x (foldr f e xs)

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
xs ++ ys = foldr _∷_ ys xs

map : ∀ {A B : Set} → (A → B) → List A → List B
map f = foldr (λ x ys → f x ∷ ys) []

sum : List Nat → Nat
sum = foldr _+_ 0

length : ∀ {A : Set} → List A → Nat
length = foldr (λ _ n → suc n) 0

-- Fusion: a function that turns one fold's step into another's can be
-- pushed inside the fold. One induction on the list proves it for all
-- folds at once.
fusion : ∀ {A B C : Set} (h : B → C) {f : A → B → B} {g : A → C → C} {e : B} →
         (∀ x y → h (f x y) ≡ g x (h y)) → ∀ xs → h (foldr f e xs) ≡ foldr g (h e) xs
fusion h step []       = refl
fusion h {g = g} step (x ∷ xs) = trans (step x _) (cong (g x) (fusion h step xs))

-- Folding an append folds the second list first.
foldr-++ : ∀ {A B : Set} (f : A → B → B) e xs ys → foldr f e (xs ++ ys) ≡ foldr f (foldr f e ys) xs
foldr-++ f e []       ys = refl
foldr-++ f e (x ∷ xs) ys = cong (f x) (foldr-++ f e xs ys)

-- Sums of appended lists add, by fusion with (_+ sum ys).
sum-++ : ∀ xs ys → sum (xs ++ ys) ≡ sum xs + sum ys
sum-++ xs ys = trans (foldr-++ _+_ 0 xs ys) (sym (fusion (_+ sum ys) (λ x y → +-assoc x y (sum ys)) xs))

-- Mapping keeps the length and composes.
length-map : ∀ {A B : Set} (f : A → B) xs → length (map f xs) ≡ length xs
length-map f []       = refl
length-map f (x ∷ xs) = cong suc (length-map f xs)

map-∘ : ∀ {A B C : Set} (g : B → C) (f : A → B) xs → map g (map f xs) ≡ map (λ x → g (f x)) xs
map-∘ g f []       = refl
map-∘ g f (x ∷ xs) = cong (g (f x) ∷_) (map-∘ g f xs)

length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

-- Binary trees: the induction hypothesis covers both subtrees.
data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

mapT : ∀ {A B : Set} → (A → B) → Tree A → Tree B
mapT f leaf         = leaf
mapT f (node l x r) = node (mapT f l) (f x) (mapT f r)

size : ∀ {A : Set} → Tree A → Nat
size leaf         = 0
size (node l _ r) = size l + suc (size r)

total : Tree Nat → Nat
total leaf         = 0
total (node l x r) = total l + (x + total r)

flatten : ∀ {A : Set} → Tree A → List A
flatten leaf         = []
flatten (node l x r) = flatten l ++ (x ∷ flatten r)

size-map : ∀ {A B : Set} (f : A → B) t → size (mapT f t) ≡ size t
size-map f leaf         = refl
size-map f (node l x r) = cong₂ (λ m n → m + suc n) (size-map f l) (size-map f r)

-- Flattening keeps the size and the total, and commutes with mapping.
length-flatten : ∀ {A : Set} (t : Tree A) → length (flatten t) ≡ size t
length-flatten leaf         = refl
length-flatten (node l x r) =
  trans (length-++ (flatten l) _) (cong₂ (λ m n → m + suc n) (length-flatten l) (length-flatten r))

sum-flatten : ∀ t → sum (flatten t) ≡ total t
sum-flatten leaf         = refl
sum-flatten (node l x r) =
  trans (sum-++ (flatten l) _) (cong₂ (λ m n → m + (x + n)) (sum-flatten l) (sum-flatten r))

map-++ : ∀ {A B : Set} (f : A → B) xs ys → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

flatten-map : ∀ {A B : Set} (f : A → B) t → flatten (mapT f t) ≡ map f (flatten t)
flatten-map f leaf         = refl
flatten-map f (node l x r) =
  trans (cong₂ (λ u v → u ++ (f x ∷ v)) (flatten-map f l) (flatten-map f r))
        (sym (map-++ f (flatten l) _))

example : Tree Nat
example = node (node leaf 1 leaf) 2 (node leaf 3 (node leaf 4 leaf))

checks : total example ≡ sum (flatten example)
checks = refl
