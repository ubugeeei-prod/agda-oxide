module tensors where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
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

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

infixr 4 _,_

------------------------------------------------------------------------
-- Vectors and their indices

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C : Set} {n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

replicate : ∀ {A : Set} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

lookup : ∀ {A : Set} {n} → Vec A n → Fin n → A
lookup (x ∷ xs) zero    = x
lookup (x ∷ xs) (suc i) = lookup xs i

head : ∀ {A : Set} {n} → Vec A (suc n) → A
head (x ∷ _) = x

tail : ∀ {A : Set} {n} → Vec A (suc n) → Vec A n
tail (_ ∷ xs) = xs

infixr 5 _++_

_++_ : ∀ {A : Set} {m n} → Vec A m → Vec A n → Vec A (m + n)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

sum : ∀ {n} → Vec Nat n → Nat
sum []       = 0
sum (x ∷ xs) = x + sum xs

module _ {A : Set} where

  -- A vector is determined by its entries.
  ext : ∀ {n} (xs ys : Vec A n) → (∀ i → lookup xs i ≡ lookup ys i) → xs ≡ ys
  ext []       []       h = refl
  ext (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h zero) (ext xs ys (λ i → h (suc i)))

  map-id : ∀ {n} (xs : Vec A n) → map (λ x → x) xs ≡ xs
  map-id []       = refl
  map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  map-cong : ∀ {B : Set} {n} {f g : A → B} → (∀ x → f x ≡ g x) → (xs : Vec A n) → map f xs ≡ map g xs
  map-cong eq []       = refl
  map-cong eq (x ∷ xs) = cong₂ _∷_ (eq x) (map-cong eq xs)

map-∘ : ∀ {A B C : Set} {n} (g : B → C) (f : A → B) (xs : Vec A n) →
        map g (map f xs) ≡ map (λ x → g (f x)) xs
map-∘ g f []       = refl
map-∘ g f (x ∷ xs) = cong (g (f x) ∷_) (map-∘ g f xs)

lookup-map : ∀ {A B : Set} {n} (f : A → B) (xs : Vec A n) i → lookup (map f xs) i ≡ f (lookup xs i)
lookup-map f (x ∷ xs) zero    = refl
lookup-map f (x ∷ xs) (suc i) = lookup-map f xs i

lookup-zipWith : ∀ {A B C : Set} {n} (f : A → B → C) (xs : Vec A n) ys i →
                 lookup (zipWith f xs ys) i ≡ f (lookup xs i) (lookup ys i)
lookup-zipWith f (x ∷ xs) (y ∷ ys) zero    = refl
lookup-zipWith f (x ∷ xs) (y ∷ ys) (suc i) = lookup-zipWith f xs ys i

lookup-replicate : ∀ {A : Set} {n} (x : A) (i : Fin n) → lookup (replicate n x) i ≡ x
lookup-replicate x zero    = refl
lookup-replicate x (suc i) = lookup-replicate x i

------------------------------------------------------------------------
-- Tensors: one nested vector per axis
--
-- A tensor of shape (d₁ ∷ d₂ ∷ … ∷ []) has d₁ · d₂ · … entries. The empty
-- shape is a scalar. A multi-index picks one coordinate per axis.

Tensor : List Nat → Set → Set
Tensor []      A = A
Tensor (n ∷ s) A = Vec (Tensor s A) n

Index : List Nat → Set
Index []      = ⊤
Index (n ∷ s) = Fin n × Index s

-- The number of entries.
size : List Nat → Nat
size []      = 1
size (n ∷ s) = n * size s

lookupT : ∀ {A : Set} s → Tensor s A → Index s → A
lookupT []      x tt      = x
lookupT (n ∷ s) t (i , j) = lookupT s (lookup t i) j

-- Elementwise operations recurse on the shape.
mapT : ∀ {A B : Set} s → (A → B) → Tensor s A → Tensor s B
mapT []      f x = f x
mapT (n ∷ s) f t = map (mapT s f) t

zipWithT : ∀ {A B C : Set} s → (A → B → C) → Tensor s A → Tensor s B → Tensor s C
zipWithT []      f x y = f x y
zipWithT (n ∷ s) f t u = zipWith (zipWithT s f) t u

pureT : ∀ {A : Set} s → A → Tensor s A
pureT []      x = x
pureT (n ∷ s) x = replicate n (pureT s x)

------------------------------------------------------------------------
-- Elementwise laws, at every rank

module _ {A : Set} where

  mapT-id : ∀ s (t : Tensor s A) → mapT s (λ x → x) t ≡ t
  mapT-id []      x = refl
  mapT-id (n ∷ s) t = trans (map-cong (mapT-id s) t) (map-id t)

mapT-∘ : ∀ {A B C : Set} s (g : B → C) (f : A → B) (t : Tensor s A) →
         mapT s g (mapT s f t) ≡ mapT s (λ x → g (f x)) t
mapT-∘ []      g f x = refl
mapT-∘ (n ∷ s) g f t = trans (map-∘ (mapT s g) (mapT s f) t) (map-cong (mapT-∘ s g f) t)

-- Every elementwise operation is what it says at each multi-index.
lookupT-mapT : ∀ {A B : Set} s (f : A → B) t ix → lookupT s (mapT s f t) ix ≡ f (lookupT s t ix)
lookupT-mapT []      f x tt      = refl
lookupT-mapT (n ∷ s) f t (i , j) =
  trans (cong (λ r → lookupT s r j) (lookup-map (mapT s f) t i)) (lookupT-mapT s f (lookup t i) j)

lookupT-zipWithT : ∀ {A B C : Set} s (f : A → B → C) t u ix →
                   lookupT s (zipWithT s f t u) ix ≡ f (lookupT s t ix) (lookupT s u ix)
lookupT-zipWithT []      f x y tt      = refl
lookupT-zipWithT (n ∷ s) f t u (i , j) =
  trans (cong (λ r → lookupT s r j) (lookup-zipWith (zipWithT s f) t u i))
        (lookupT-zipWithT s f (lookup t i) (lookup u i) j)

lookupT-pureT : ∀ {A : Set} s (x : A) ix → lookupT s (pureT s x) ix ≡ x
lookupT-pureT []      x tt      = refl
lookupT-pureT (n ∷ s) x (i , j) =
  trans (cong (λ r → lookupT s r j) (lookup-replicate (pureT s x) i)) (lookupT-pureT s x j)

-- Commutativity is inherited entrywise.
zipWithT-comm : ∀ {A B : Set} s (f : A → A → B) → (∀ x y → f x y ≡ f y x) →
                (t u : Tensor s A) → zipWithT s f t u ≡ zipWithT s f u t
zipWithT-comm []      f comm x y = comm x y
zipWithT-comm (n ∷ s) f comm t u = go t u
  where
  go : ∀ {k} (t u : Vec (Tensor s _) k) → zipWith (zipWithT s f) t u ≡ zipWith (zipWithT s f) u t
  go []       []       = refl
  go (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (zipWithT-comm s f comm x y) (go xs ys)

------------------------------------------------------------------------
-- Rank 2: transposition

transpose : ∀ {A : Set} {m n} → Tensor (m ∷ n ∷ []) A → Tensor (n ∷ m ∷ []) A
transpose {n = n} []           = replicate n []
transpose         (row ∷ rows) = zipWith _∷_ row (transpose rows)

-- The defining property: the entry at (j, i) is the original entry at (i, j).
lookup-transpose : ∀ {A : Set} {m n} (t : Tensor (m ∷ n ∷ []) A) i j →
                   lookup (lookup (transpose t) j) i ≡ lookup (lookup t i) j
lookup-transpose (row ∷ rows) zero j =
  cong (λ r → lookup r zero) (lookup-zipWith _∷_ row (transpose rows) j)
lookup-transpose (row ∷ rows) (suc i) j =
  trans (cong (λ r → lookup r (suc i)) (lookup-zipWith _∷_ row (transpose rows) j))
        (lookup-transpose rows i j)

-- Matrices are determined by their entries.
ext₂ : ∀ {A : Set} {m n} (t u : Tensor (m ∷ n ∷ []) A) →
       (∀ i j → lookup (lookup t i) j ≡ lookup (lookup u i) j) → t ≡ u
ext₂ t u h = ext t u (λ i → ext (lookup t i) (lookup u i) (h i))

transpose-involutive : ∀ {A : Set} {m n} (t : Tensor (m ∷ n ∷ []) A) → transpose (transpose t) ≡ t
transpose-involutive t =
  ext₂ _ _ λ i j → trans (lookup-transpose (transpose t) j i) (lookup-transpose t i j)

-- Transposition commutes with every elementwise map.
transpose-mapT : ∀ {A B : Set} {m n} (f : A → B) (t : Tensor (m ∷ n ∷ []) A) →
                 transpose (mapT (m ∷ n ∷ []) f t) ≡ mapT (n ∷ m ∷ []) f (transpose t)
transpose-mapT f t = ext₂ _ _ λ j i →
  trans (lookup-transpose (mapT _ f t) i j)
   (trans (lookupT-mapT (_ ∷ _ ∷ []) f t (i , j , tt))
          (sym (trans (lookupT-mapT (_ ∷ _ ∷ []) f (transpose t) (j , i , tt))
                      (cong f (lookup-transpose t i j)))))

------------------------------------------------------------------------
-- Outer products, diagonals and traces

outer : ∀ {A B C : Set} {m n} → (A → B → C) → Vec A m → Vec B n → Tensor (m ∷ n ∷ []) C
outer f u v = map (λ x → map (f x) v) u

lookup-outer : ∀ {A B C : Set} {m n} (f : A → B → C) (u : Vec A m) (v : Vec B n) i j →
               lookup (lookup (outer f u v) i) j ≡ f (lookup u i) (lookup v j)
lookup-outer f u v i j =
  trans (cong (λ r → lookup r j) (lookup-map (λ x → map (f x) v) u i)) (lookup-map (f (lookup u i)) v j)

-- Transposing an outer product swaps its factors.
transpose-outer : ∀ {A B C : Set} {m n} (f : A → B → C) (u : Vec A m) (v : Vec B n) →
                  transpose (outer f u v) ≡ outer (λ y x → f x y) v u
transpose-outer f u v = ext₂ _ _ λ j i →
  trans (lookup-transpose (outer f u v) i j)
        (trans (lookup-outer f u v i j) (sym (lookup-outer (λ y x → f x y) v u j i)))

diag : ∀ {A : Set} {n} → Tensor (n ∷ n ∷ []) A → Vec A n
diag []           = []
diag (row ∷ rows) = head row ∷ diag (map tail rows)

lookup-tail : ∀ {A : Set} {k} (v : Vec A (suc k)) j → lookup (tail v) j ≡ lookup v (suc j)
lookup-tail (_ ∷ _) j = refl

lookup-diag : ∀ {A : Set} {n} (t : Tensor (n ∷ n ∷ []) A) i → lookup (diag t) i ≡ lookup (lookup t i) i
lookup-diag ((x ∷ _) ∷ rows) zero    = refl
lookup-diag (row ∷ rows)     (suc i) =
  trans (lookup-diag (map tail rows) i)
        (trans (cong (λ r → lookup r i) (lookup-map tail rows i)) (lookup-tail (lookup rows i) i))

-- The diagonal, and so the trace, is invariant under transposition.
diag-transpose : ∀ {A : Set} {n} (t : Tensor (n ∷ n ∷ []) A) → diag (transpose t) ≡ diag t
diag-transpose t = ext _ _ λ i →
  trans (lookup-diag (transpose t) i) (trans (lookup-transpose t i i) (sym (lookup-diag t i)))

trace : ∀ {n} → Tensor (n ∷ n ∷ []) Nat → Nat
trace t = sum (diag t)

trace-transpose : ∀ {n} (t : Tensor (n ∷ n ∷ []) Nat) → trace (transpose t) ≡ trace t
trace-transpose t = cong sum (diag-transpose t)

------------------------------------------------------------------------
-- Reshaping: row-major flattening at every rank, inverse both ways

module _ {A : Set} where

  splitAt : ∀ m {n} → Vec A (m + n) → Vec A m × Vec A n
  splitAt zero    xs       = [] , xs
  splitAt (suc m) (x ∷ xs) with splitAt m xs
  ... | ys , zs = (x ∷ ys) , zs

  splitAt-++ : ∀ {m n} (xs : Vec A m) (ys : Vec A n) → splitAt m (xs ++ ys) ≡ (xs , ys)
  splitAt-++ []       ys = refl
  splitAt-++ (x ∷ xs) ys rewrite splitAt-++ xs ys = refl

  ++-splitAt : ∀ m {n} (xs : Vec A (m + n)) →
               _×_.fst (splitAt m xs) ++ _×_.snd (splitAt m xs) ≡ xs
  ++-splitAt zero    xs       = refl
  ++-splitAt (suc m) (x ∷ xs) with splitAt m xs | ++-splitAt m xs
  ... | ys , zs | eq = cong (x ∷_) eq

  -- Concatenate m rows of length n, and cut them apart again.
  concat : ∀ {m n} → Vec (Vec A n) m → Vec A (m * n)
  concat []         = []
  concat (xs ∷ xss) = xs ++ concat xss

  split : ∀ m n → Vec A (m * n) → Vec (Vec A n) m
  split zero    n xs = []
  split (suc m) n xs = _×_.fst (splitAt n xs) ∷ split m n (_×_.snd (splitAt n xs))

  split-concat : ∀ m n (xss : Vec (Vec A n) m) → split m n (concat xss) ≡ xss
  split-concat zero    n []         = refl
  split-concat (suc m) n (xs ∷ xss) rewrite splitAt-++ xs (concat xss) =
    cong (xs ∷_) (split-concat m n xss)

  concat-split : ∀ m n (xs : Vec A (m * n)) → concat (split m n xs) ≡ xs
  concat-split zero    n []  = refl
  concat-split (suc m) n xs  =
    trans (cong (_×_.fst (splitAt n xs) ++_) (concat-split m n (_×_.snd (splitAt n xs))))
          (++-splitAt n xs)

  -- Any tensor flattens to a vector of all its entries, and back.
  flatten : ∀ s → Tensor s A → Vec A (size s)
  flatten []      x = x ∷ []
  flatten (n ∷ s) t = concat (map (flatten s) t)

  unflatten : ∀ s → Vec A (size s) → Tensor s A
  unflatten []      (x ∷ []) = x
  unflatten (n ∷ s) xs       = map (unflatten s) (split n (size s) xs)

  unflatten-flatten : ∀ s (t : Tensor s A) → unflatten s (flatten s t) ≡ t
  unflatten-flatten []      x = refl
  unflatten-flatten (n ∷ s) t =
    trans (cong (map (unflatten s)) (split-concat n (size s) (map (flatten s) t)))
     (trans (map-∘ (unflatten s) (flatten s) t)
            (trans (map-cong (unflatten-flatten s) t) (map-id t)))

  flatten-unflatten : ∀ s (xs : Vec A (size s)) → flatten s (unflatten s xs) ≡ xs
  flatten-unflatten []      (x ∷ []) = refl
  flatten-unflatten (n ∷ s) xs =
    trans (cong concat (trans (map-∘ (flatten s) (unflatten s) (split n (size s) xs))
                              (trans (map-cong (flatten-unflatten s) _) (map-id _))))
          (concat-split n (size s) xs)

------------------------------------------------------------------------
-- Examples

grid : Tensor (2 ∷ 3 ∷ []) Nat
grid = (1 ∷ 2 ∷ 3 ∷ []) ∷ (4 ∷ 5 ∷ 6 ∷ []) ∷ []

columns : transpose grid ≡ (1 ∷ 4 ∷ []) ∷ (2 ∷ 5 ∷ []) ∷ (3 ∷ 6 ∷ []) ∷ []
columns = refl

doubled : flatten (2 ∷ 3 ∷ []) (zipWithT (2 ∷ 3 ∷ []) _+_ grid grid) ≡ 2 ∷ 4 ∷ 6 ∷ 8 ∷ 10 ∷ 12 ∷ []
doubled = refl

cube : Tensor (2 ∷ 2 ∷ 2 ∷ []) Nat
cube = unflatten (2 ∷ 2 ∷ 2 ∷ []) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [])

corner : lookupT (2 ∷ 2 ∷ 2 ∷ []) cube (suc zero , zero , suc zero , tt) ≡ 5
corner = refl

table : outer _*_ (1 ∷ 2 ∷ 3 ∷ []) (1 ∷ 10 ∷ []) ≡ (1 ∷ 10 ∷ []) ∷ (2 ∷ 20 ∷ []) ∷ (3 ∷ 30 ∷ []) ∷ []
table = refl

square : Tensor (3 ∷ 3 ∷ []) Nat
square = (1 ∷ 2 ∷ 3 ∷ []) ∷ (4 ∷ 5 ∷ 6 ∷ []) ∷ (7 ∷ 8 ∷ 9 ∷ []) ∷ []

fifteen : trace square ≡ 15
fifteen = refl
