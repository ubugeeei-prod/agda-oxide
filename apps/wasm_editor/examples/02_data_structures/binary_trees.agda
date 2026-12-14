module binary_trees where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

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

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

------------------------------------------------------------------------
-- Natural numbers: addition, order, maximum and powers of two

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

n≤m+n : ∀ m n → n ≤ m + n
n≤m+n m n = subst (n ≤_) (+-comm n m) (m≤m+n n m)

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ {b = b} z≤n q = ≤-trans q (n≤m+n b _)
+-mono-≤ (s≤s p) q = s≤s (+-mono-≤ p q)

infixl 6 _⊔_

_⊔_ : Nat → Nat → Nat
zero  ⊔ n     = n
suc m ⊔ zero  = suc m
suc m ⊔ suc n = suc (m ⊔ n)

⊔-comm : ∀ m n → m ⊔ n ≡ n ⊔ m
⊔-comm zero    zero    = refl
⊔-comm zero    (suc n) = refl
⊔-comm (suc m) zero    = refl
⊔-comm (suc m) (suc n) = cong suc (⊔-comm m n)

⊔-idem : ∀ n → n ⊔ n ≡ n
⊔-idem zero    = refl
⊔-idem (suc n) = cong suc (⊔-idem n)

m≤m⊔n : ∀ m n → m ≤ m ⊔ n
m≤m⊔n zero    n       = z≤n
m≤m⊔n (suc m) zero    = ≤-refl
m≤m⊔n (suc m) (suc n) = s≤s (m≤m⊔n m n)

n≤m⊔n : ∀ m n → n ≤ m ⊔ n
n≤m⊔n m n = subst (n ≤_) (⊔-comm n m) (m≤m⊔n n m)

⊔-lub : ∀ {m n k} → m ≤ k → n ≤ k → m ⊔ n ≤ k
⊔-lub {zero}          _       q       = q
⊔-lub {suc m} {zero}  p       _       = p
⊔-lub {suc m} {suc n} (s≤s p) (s≤s q) = s≤s (⊔-lub p q)

2^_ : Nat → Nat
2^ zero  = 1
2^ suc n = 2^ n + 2^ n

2^-mono : ∀ {m n} → m ≤ n → 2^ m ≤ 2^ n
2^-mono {n = n} z≤n = ≤-trans (one≤ n) ≤-refl
  where
  one≤ : ∀ n → 1 ≤ 2^ n
  one≤ zero    = ≤-refl
  one≤ (suc n) = ≤-trans (one≤ n) (m≤m+n (2^ n) (2^ n))
2^-mono (s≤s p) = +-mono-≤ (2^-mono p) (2^-mono p)

------------------------------------------------------------------------
-- Lists, for traversals

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : ∀ {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

mapL : ∀ {A B : Set} → (A → B) → List A → List B
mapL f []       = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

reverse : ∀ {A : Set} → List A → List A
reverse []       = []
reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

module _ {A : Set} where

  ++-identityʳ : (xs : List A) → xs ++ [] ≡ xs
  ++-identityʳ []       = refl
  ++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  reverse-++ : (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
  reverse-++ []       ys = sym (++-identityʳ (reverse ys))
  reverse-++ (x ∷ xs) ys =
    trans (cong (_++ (x ∷ [])) (reverse-++ xs ys))
          (++-assoc (reverse ys) (reverse xs) (x ∷ []))

mapL-++ : ∀ {A B : Set} (f : A → B) xs ys → mapL f (xs ++ ys) ≡ mapL f xs ++ mapL f ys
mapL-++ f []       ys = refl
mapL-++ f (x ∷ xs) ys = cong (f x ∷_) (mapL-++ f xs ys)

------------------------------------------------------------------------
-- Binary trees with labels on the nodes

data Tree (A : Set) : Set where
  leaf : Tree A
  node : Tree A → A → Tree A → Tree A

module _ {A : Set} where

  size : Tree A → Nat
  size leaf         = zero
  size (node l x r) = suc (size l + size r)

  height : Tree A → Nat
  height leaf         = zero
  height (node l x r) = suc (height l ⊔ height r)

  -- The number of empty positions in the tree.
  leaves : Tree A → Nat
  leaves leaf         = 1
  leaves (node l x r) = leaves l + leaves r

  -- Mirroring swaps every pair of subtrees.
  mirror : Tree A → Tree A
  mirror leaf         = leaf
  mirror (node l x r) = node (mirror r) x (mirror l)

map : ∀ {A B : Set} → (A → B) → Tree A → Tree B
map f leaf         = leaf
map f (node l x r) = node (map f l) (f x) (map f r)

-- The recursion scheme of trees: every function above is an instance.
fold : ∀ {A B : Set} → B → (B → A → B → B) → Tree A → B
fold e n leaf         = e
fold e n (node l x r) = n (fold e n l) x (fold e n r)

------------------------------------------------------------------------
-- Functor and fold laws

map-id : ∀ {A : Set} (t : Tree A) → map (λ x → x) t ≡ t
map-id leaf         = refl
map-id (node l x r) = cong₂ (λ l′ r′ → node l′ x r′) (map-id l) (map-id r)

map-∘ : ∀ {A B C : Set} (g : B → C) (f : A → B) t → map (λ x → g (f x)) t ≡ map g (map f t)
map-∘ g f leaf         = refl
map-∘ g f (node l x r) = cong₂ (λ l′ r′ → node l′ (g (f x)) r′) (map-∘ g f l) (map-∘ g f r)

size-is-fold : ∀ {A : Set} (t : Tree A) → size t ≡ fold zero (λ l _ r → suc (l + r)) t
size-is-fold leaf         = refl
size-is-fold (node l x r) = cong₂ (λ a b → suc (a + b)) (size-is-fold l) (size-is-fold r)

-- Folding after mapping folds with the mapped label.
fold-map : ∀ {A B C : Set} (e : C) (n : C → B → C → C) (f : A → B) t →
           fold e n (map f t) ≡ fold e (λ l x r → n l (f x) r) t
fold-map e n f leaf         = refl
fold-map e n f (node l x r) = cong₂ (λ a b → n a (f x) b) (fold-map e n f l) (fold-map e n f r)

-- Fusion: a function that commutes with the algebras commutes with fold.
fold-fusion : ∀ {A B C : Set} (h : B → C) {e : B} {e′ : C}
              {n : B → A → B → B} {n′ : C → A → C → C} →
              h e ≡ e′ → (∀ a x b → h (n a x b) ≡ n′ (h a) x (h b)) →
              ∀ t → h (fold e n t) ≡ fold e′ n′ t
fold-fusion h base step leaf         = base
fold-fusion h {n′ = n′} base step (node l x r) =
  trans (step _ x _) (cong₂ (λ a b → n′ a x b) (fold-fusion h base step l)
                                               (fold-fusion h base step r))

------------------------------------------------------------------------
-- Mirroring

module _ {A : Set} where

  mirror-involutive : (t : Tree A) → mirror (mirror t) ≡ t
  mirror-involutive leaf         = refl
  mirror-involutive (node l x r) =
    cong₂ (λ l′ r′ → node l′ x r′) (mirror-involutive l) (mirror-involutive r)

  size-mirror : (t : Tree A) → size (mirror t) ≡ size t
  size-mirror leaf         = refl
  size-mirror (node l x r) =
    cong suc (trans (cong₂ _+_ (size-mirror r) (size-mirror l)) (+-comm (size r) (size l)))

  height-mirror : (t : Tree A) → height (mirror t) ≡ height t
  height-mirror leaf         = refl
  height-mirror (node l x r) =
    cong suc (trans (cong₂ _⊔_ (height-mirror r) (height-mirror l)) (⊔-comm (height r) (height l)))

mirror-map : ∀ {A B : Set} (f : A → B) t → mirror (map f t) ≡ map f (mirror t)
mirror-map f leaf         = refl
mirror-map f (node l x r) = cong₂ (λ l′ r′ → node l′ (f x) r′) (mirror-map f r) (mirror-map f l)

------------------------------------------------------------------------
-- Size and height

module _ {A : Set} where

  -- A tree with n nodes has n + 1 empty positions.
  leaves-size : (t : Tree A) → leaves t ≡ suc (size t)
  leaves-size leaf         = refl
  leaves-size (node l x r) =
    trans (cong₂ _+_ (leaves-size l) (leaves-size r)) (cong suc (+-suc (size l) (size r)))

  -- Every level holds at least one node...
  height≤size : (t : Tree A) → height t ≤ size t
  height≤size leaf         = z≤n
  height≤size (node l x r) =
    s≤s (⊔-lub (≤-trans (height≤size l) (m≤m+n (size l) (size r)))
               (≤-trans (height≤size r) (n≤m+n (size l) (size r))))

  -- ...and at most twice as many as the level above: size t ≤ 2^height − 1.
  size<2^height : (t : Tree A) → suc (size t) ≤ 2^ height t
  size<2^height leaf         = ≤-refl
  size<2^height (node l x r) =
    subst (_≤ 2^ h + 2^ h) (cong suc (+-suc (size l) (size r)))
      (+-mono-≤ (≤-trans (size<2^height l) (2^-mono (m≤m⊔n (height l) (height r))))
                (≤-trans (size<2^height r) (2^-mono (n≤m⊔n (height l) (height r)))))
    where h = height l ⊔ height r

------------------------------------------------------------------------
-- Traversals

module _ {A : Set} where

  preorder inorder postorder : Tree A → List A
  preorder leaf          = []
  preorder (node l x r)  = x ∷ (preorder l ++ preorder r)
  inorder leaf           = []
  inorder (node l x r)   = inorder l ++ (x ∷ inorder r)
  postorder leaf         = []
  postorder (node l x r) = postorder l ++ (postorder r ++ (x ∷ []))

  -- Each traversal visits every node exactly once.
  length-preorder : (t : Tree A) → length (preorder t) ≡ size t
  length-preorder leaf         = refl
  length-preorder (node l x r) =
    cong suc (trans (length-++ (preorder l) (preorder r))
                    (cong₂ _+_ (length-preorder l) (length-preorder r)))

  length-inorder : (t : Tree A) → length (inorder t) ≡ size t
  length-inorder leaf         = refl
  length-inorder (node l x r) =
    trans (length-++ (inorder l) (x ∷ inorder r))
          (trans (cong₂ (λ a b → a + suc b) (length-inorder l) (length-inorder r))
                 (+-suc (size l) (size r)))

  length-postorder : (t : Tree A) → length (postorder t) ≡ size t
  length-postorder leaf         = refl
  length-postorder (node l x r) =
    trans (length-++ (postorder l) (postorder r ++ (x ∷ [])))
          (trans (cong (length (postorder l) +_)
                       (trans (length-++ (postorder r) (x ∷ []))
                              (+-comm (length (postorder r)) 1)))
                 (trans (cong₂ (λ a b → a + suc b) (length-postorder l) (length-postorder r))
                        (+-suc (size l) (size r))))

  -- Mirroring reverses the in-order traversal...
  inorder-mirror : (t : Tree A) → inorder (mirror t) ≡ reverse (inorder t)
  inorder-mirror leaf         = refl
  inorder-mirror (node l x r) =
    trans (cong₂ (λ a b → a ++ (x ∷ b)) (inorder-mirror r) (inorder-mirror l))
          (sym (trans (reverse-++ (inorder l) (x ∷ inorder r))
                      (++-assoc (reverse (inorder r)) (x ∷ []) (reverse (inorder l)))))

  -- ...and turns the post-order traversal into the reversed pre-order one.
  preorder-mirror : (t : Tree A) → preorder (mirror t) ≡ reverse (postorder t)
  preorder-mirror leaf         = refl
  preorder-mirror (node l x r) =
    trans (cong₂ (λ a b → x ∷ (a ++ b)) (preorder-mirror r) (preorder-mirror l))
          (sym (trans (reverse-++ (postorder l) (postorder r ++ (x ∷ [])))
                      (cong (_++ reverse (postorder l)) (reverse-++ (postorder r) (x ∷ [])))))

inorder-map : ∀ {A B : Set} (f : A → B) t → inorder (map f t) ≡ mapL f (inorder t)
inorder-map f leaf         = refl
inorder-map f (node l x r) =
  trans (cong₂ (λ a b → a ++ (f x ∷ b)) (inorder-map f l) (inorder-map f r))
        (sym (mapL-++ f (inorder l) (x ∷ inorder r)))

------------------------------------------------------------------------
-- Perfect trees: every leaf at the same depth

data Perfect {A : Set} : Nat → Tree A → Set where
  leaf : Perfect zero leaf
  node : ∀ {n l r} (x : A) → Perfect n l → Perfect n r → Perfect (suc n) (node l x r)

module _ {A : Set} where

  perfect-height : ∀ {n} {t : Tree A} → Perfect n t → height t ≡ n
  perfect-height leaf               = refl
  perfect-height (node {n} x p q) =
    cong suc (trans (cong₂ _⊔_ (perfect-height p) (perfect-height q)) (⊔-idem n))

  -- Perfect trees meet the bound size t ≤ 2^height − 1 exactly.
  perfect-size : ∀ {n} {t : Tree A} → Perfect n t → suc (size t) ≡ 2^ n
  perfect-size leaf                         = refl
  perfect-size (node {l = l} {r} x p q) =
    trans (cong suc (sym (+-suc (size l) (size r))))
          (cong₂ _+_ (perfect-size p) (perfect-size q))

  perfect-mirror : ∀ {n} {t : Tree A} → Perfect n t → Perfect n (mirror t)
  perfect-mirror leaf         = leaf
  perfect-mirror (node x p q) = node x (perfect-mirror q) (perfect-mirror p)

-- The perfect tree of height n, labelled with the height of each subtree.
full : Nat → Tree Nat
full zero    = leaf
full (suc n) = node (full n) n (full n)

full-perfect : ∀ n → Perfect n (full n)
full-perfect zero    = leaf
full-perfect (suc n) = node n (full-perfect n) (full-perfect n)

------------------------------------------------------------------------
-- Examples

example : Tree Nat
example = node (node leaf 1 leaf) 2 (node (node leaf 3 leaf) 4 leaf)

pre : preorder example ≡ 2 ∷ 1 ∷ 4 ∷ 3 ∷ []
pre = refl

in- : inorder example ≡ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []
in- = refl

post : postorder example ≡ 1 ∷ 3 ∷ 4 ∷ 2 ∷ []
post = refl

full-3 : inorder (full 3) ≡ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ []
full-3 = refl

seven : suc (size (full 3)) ≡ 8
seven = perfect-size (full-perfect 3)
