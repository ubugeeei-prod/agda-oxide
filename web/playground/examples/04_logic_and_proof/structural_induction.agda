module structural_induction where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Structural induction follows the constructors of a datatype: a proof
-- for x ∷ xs may use the proof for xs, and a proof for a node may use the
-- proofs for both subtrees. Mathematical induction is the special case of
-- the naturals. Well-founded induction instead allows any smaller value,
-- not just an immediate part.

------------------------------------------------------------------------
-- Equality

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

------------------------------------------------------------------------
-- Lists

-- The induction principle of lists, as a dependent eliminator: a proof
-- for x ∷ xs may use the proof for xs.
list-ind : ∀ {A : Set} (P : List A → Set) → P [] →
           (∀ x xs → P xs → P (x ∷ xs)) → ∀ xs → P xs
list-ind P nil cons []       = nil
list-ind P nil cons (x ∷ xs) = cons x xs (list-ind P nil cons xs)

-- The right fold replaces [] and _∷_.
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

-- The universal property of foldr: a function that satisfies the two
-- fold equations is the fold, at every list. So a fold is determined by
-- what it does on each constructor.
foldr-unique : ∀ {A B : Set} (h : List A → B) (f : A → B → B) (e : B) →
               h [] ≡ e → (∀ x xs → h (x ∷ xs) ≡ f x (h xs)) →
               ∀ xs → h xs ≡ foldr f e xs
foldr-unique h f e nil cons = list-ind (λ xs → h xs ≡ foldr f e xs) nil
  (λ x xs ih → trans (cons x xs) (cong (f x) ih))

-- For instance, folding with the constructors is the identity.
foldr-id : ∀ {A : Set} (xs : List A) → xs ≡ foldr _∷_ [] xs
foldr-id = foldr-unique (λ xs → xs) _∷_ [] refl (λ _ _ → refl)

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

------------------------------------------------------------------------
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

-- The fold of trees, with its universal property and fusion law.
foldT : ∀ {A B : Set} → (B → A → B → B) → B → Tree A → B
foldT n e leaf         = e
foldT n e (node l x r) = n (foldT n e l) x (foldT n e r)

foldT-unique : ∀ {A B : Set} (h : Tree A → B) (n : B → A → B → B) (e : B) →
               h leaf ≡ e → (∀ l x r → h (node l x r) ≡ n (h l) x (h r)) →
               ∀ t → h t ≡ foldT n e t
foldT-unique h n e nil nd leaf         = nil
foldT-unique h n e nil nd (node l x r) =
  trans (nd l x r) (cong₂ (λ u v → n u x v) (foldT-unique h n e nil nd l)
                                            (foldT-unique h n e nil nd r))

-- Size, total and flattening are all tree folds.
size-fold : ∀ {A : Set} (t : Tree A) → size t ≡ foldT (λ m _ n → m + suc n) 0 t
size-fold = foldT-unique size _ 0 refl (λ _ _ _ → refl)

flatten-fold : ∀ {A : Set} (t : Tree A) → flatten t ≡ foldT (λ u x v → u ++ (x ∷ v)) [] t
flatten-fold = foldT-unique flatten _ [] refl (λ _ _ _ → refl)

foldT-fusion : ∀ {A B C : Set} (h : B → C) {n : B → A → B → B} {m : C → A → C → C} {e : B} →
               (∀ u x v → h (n u x v) ≡ m (h u) x (h v)) →
               ∀ t → h (foldT n e t) ≡ foldT m (h e) t
foldT-fusion h step leaf         = refl
foldT-fusion h {m = m} step (node l x r) =
  trans (step _ x _) (cong₂ (λ u v → m u x v) (foldT-fusion h step l) (foldT-fusion h step r))

example : Tree Nat
example = node (node leaf 1 leaf) 2 (node leaf 3 (node leaf 4 leaf))

checks : total example ≡ sum (flatten example)
checks = refl

------------------------------------------------------------------------
-- Rose trees: any number of children. Induction is nested: a proof
-- about a tree uses proofs about every tree in its list of children,
-- so the functions on trees and on forests are defined together.

data Rose (A : Set) : Set where
  rose : A → List (Rose A) → Rose A

mapR  : ∀ {A B : Set} → (A → B) → Rose A → Rose B
mapRs : ∀ {A B : Set} → (A → B) → List (Rose A) → List (Rose B)
mapR  f (rose x ts) = rose (f x) (mapRs f ts)
mapRs f []          = []
mapRs f (t ∷ ts)    = mapR f t ∷ mapRs f ts

sizeR  : ∀ {A : Set} → Rose A → Nat
sizesR : ∀ {A : Set} → List (Rose A) → Nat
sizeR  (rose x ts) = suc (sizesR ts)
sizesR []          = 0
sizesR (t ∷ ts)    = sizeR t + sizesR ts

-- Preorder traversal.
preorder  : ∀ {A : Set} → Rose A → List A
preorders : ∀ {A : Set} → List (Rose A) → List A
preorder  (rose x ts) = x ∷ preorders ts
preorders []          = []
preorders (t ∷ ts)    = preorder t ++ preorders ts

-- The functor laws for rose trees, by nested induction.
mapR-id  : ∀ {A : Set} (t : Rose A) → mapR (λ x → x) t ≡ t
mapRs-id : ∀ {A : Set} (ts : List (Rose A)) → mapRs (λ x → x) ts ≡ ts
mapR-id  (rose x ts) = cong (rose x) (mapRs-id ts)
mapRs-id []          = refl
mapRs-id (t ∷ ts)    = cong₂ _∷_ (mapR-id t) (mapRs-id ts)

mapR-∘  : ∀ {A B C : Set} (g : B → C) (f : A → B) t →
          mapR g (mapR f t) ≡ mapR (λ x → g (f x)) t
mapRs-∘ : ∀ {A B C : Set} (g : B → C) (f : A → B) ts →
          mapRs g (mapRs f ts) ≡ mapRs (λ x → g (f x)) ts
mapR-∘  g f (rose x ts) = cong (rose (g (f x))) (mapRs-∘ g f ts)
mapRs-∘ g f []          = refl
mapRs-∘ g f (t ∷ ts)    = cong₂ _∷_ (mapR-∘ g f t) (mapRs-∘ g f ts)

-- The traversal visits every node once.
length-preorder  : ∀ {A : Set} (t : Rose A) → length (preorder t) ≡ sizeR t
length-preorders : ∀ {A : Set} (ts : List (Rose A)) → length (preorders ts) ≡ sizesR ts
length-preorder  (rose x ts) = cong suc (length-preorders ts)
length-preorders []          = refl
length-preorders (t ∷ ts)    =
  trans (length-++ (preorder t) _) (cong₂ _+_ (length-preorder t) (length-preorders ts))

------------------------------------------------------------------------
-- Expression trees: substitution and evaluation

data Expr : Set where
  var     : Nat → Expr
  lit     : Nat → Expr
  _⊕_ _⊗_ : Expr → Expr → Expr

eval : (Nat → Nat) → Expr → Nat
eval ρ (var x) = ρ x
eval ρ (lit n) = n
eval ρ (a ⊕ b) = eval ρ a + eval ρ b
eval ρ (a ⊗ b) = eval ρ a * eval ρ b

-- Replace every variable by an expression.
subst : (Nat → Expr) → Expr → Expr
subst σ (var x) = σ x
subst σ (lit n) = lit n
subst σ (a ⊕ b) = subst σ a ⊕ subst σ b
subst σ (a ⊗ b) = subst σ a ⊗ subst σ b

-- The substitution lemma: evaluating after substituting is evaluating in
-- the environment of the substituted values.
eval-subst : ∀ ρ σ e → eval ρ (subst σ e) ≡ eval (λ x → eval ρ (σ x)) e
eval-subst ρ σ (var x) = refl
eval-subst ρ σ (lit n) = refl
eval-subst ρ σ (a ⊕ b) = cong₂ _+_ (eval-subst ρ σ a) (eval-subst ρ σ b)
eval-subst ρ σ (a ⊗ b) = cong₂ _*_ (eval-subst ρ σ a) (eval-subst ρ σ b)

-- Substitution is a monad: var is its unit and substitutions compose.
subst-var : ∀ e → subst var e ≡ e
subst-var (var x) = refl
subst-var (lit n) = refl
subst-var (a ⊕ b) = cong₂ _⊕_ (subst-var a) (subst-var b)
subst-var (a ⊗ b) = cong₂ _⊗_ (subst-var a) (subst-var b)

subst-subst : ∀ σ τ e → subst σ (subst τ e) ≡ subst (λ x → subst σ (τ x)) e
subst-subst σ τ (var x) = refl
subst-subst σ τ (lit n) = refl
subst-subst σ τ (a ⊕ b) = cong₂ _⊕_ (subst-subst σ τ a) (subst-subst σ τ b)
subst-subst σ τ (a ⊗ b) = cong₂ _⊗_ (subst-subst σ τ a) (subst-subst σ τ b)

-- (x + 1) * y with x := 2 * z and y := z + z, at z = 3.
substituted : eval (λ _ → 3) (subst (λ { 0 → lit 2 ⊗ var 2 ; _ → var 2 ⊕ var 2 })
                                    ((var 0 ⊕ lit 1) ⊗ var 1)) ≡ 42
substituted = refl
