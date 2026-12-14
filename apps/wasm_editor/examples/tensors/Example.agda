module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_ _++_

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

replicate : ∀ {A} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

-- A tensor of shape (d₁ ∷ d₂ ∷ … ∷ []) nests one vector per dimension.
-- The empty shape is a scalar.
Tensor : List Nat → Set → Set
Tensor []      A = A
Tensor (n ∷ s) A = Vec (Tensor s A) n

-- Elementwise operations recurse on the shape.
mapT : ∀ {A B} s → (A → B) → Tensor s A → Tensor s B
mapT []      f x = f x
mapT (n ∷ s) f t = map (mapT s f) t

zipWithT : ∀ {A B C} s → (A → B → C) → Tensor s A → Tensor s B → Tensor s C
zipWithT []      f x y = f x y
zipWithT (n ∷ s) f t u = zipWith (zipWithT s f) t u

-- Mapping twice is mapping once with the composite, at every rank.
map-∘ : ∀ {A B C n} (g : B → C) (f : A → B) (xs : Vec A n) →
        map g (map f xs) ≡ map (λ x → g (f x)) xs
map-∘ g f []       = refl
map-∘ g f (x ∷ xs) = cong (g (f x) ∷_) (map-∘ g f xs)

map-cong : ∀ {A B n} {f g : A → B} → (∀ x → f x ≡ g x) → (xs : Vec A n) → map f xs ≡ map g xs
map-cong eq []       = refl
map-cong eq (x ∷ xs) = cong₂ _∷_ (eq x) (map-cong eq xs)

mapT-∘ : ∀ {A B C} s (g : B → C) (f : A → B) (t : Tensor s A) →
         mapT s g (mapT s f t) ≡ mapT s (λ x → g (f x)) t
mapT-∘ []      g f x = refl
mapT-∘ (n ∷ s) g f t = trans (map-∘ (mapT s g) (mapT s f) t) (map-cong (mapT-∘ s g f) t)

-- Transposition swaps the two axes of a rank-2 tensor.
transpose : ∀ {A m n} → Tensor (m ∷ n ∷ []) A → Tensor (n ∷ m ∷ []) A
transpose {n = n} []           = replicate n []
transpose         (row ∷ rows) = zipWith _∷_ row (transpose rows)

-- Prepending a column becomes prepending a row.
transpose-column : ∀ {A m n} (xs : Vec A n) (t : Tensor (n ∷ m ∷ []) A) →
                   transpose (zipWith _∷_ xs t) ≡ xs ∷ transpose t
transpose-column []       []       = refl
transpose-column (x ∷ xs) (r ∷ t)  = cong (zipWith _∷_ (x ∷ r)) (transpose-column xs t)

empty : ∀ {A} (v : Vec A zero) → v ≡ []
empty [] = refl

transpose-involutive : ∀ {A m n} (t : Tensor (m ∷ n ∷ []) A) → transpose (transpose t) ≡ t
transpose-involutive []           = empty _
transpose-involutive (row ∷ rows) =
  trans (transpose-column row (transpose rows)) (cong (row ∷_) (transpose-involutive rows))

-- Reshaping: a 2-axis tensor stores its m × n entries in row-major order.
_++_ : ∀ {A m n} → Vec A m → Vec A n → Vec A (m + n)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

flatten : ∀ {A m n} → Tensor (m ∷ n ∷ []) A → Tensor (m * n ∷ []) A
flatten []           = []
flatten (row ∷ rows) = row ++ flatten rows

splitAt : ∀ {A} m {n} → Vec A (m + n) → Vec A m × Vec A n
splitAt zero    xs       = [] , xs
splitAt (suc m) (x ∷ xs) with splitAt m xs
... | ys , zs = (x ∷ ys) , zs

unflatten : ∀ {A} m n → Tensor (m * n ∷ []) A → Tensor (m ∷ n ∷ []) A
unflatten zero    n xs = []
unflatten (suc m) n xs with splitAt n xs
... | row , rest = row ∷ unflatten m n rest

splitAt-++ : ∀ {A m n} (xs : Vec A m) (ys : Vec A n) → splitAt m (xs ++ ys) ≡ (xs , ys)
splitAt-++ []       ys = refl
splitAt-++ (x ∷ xs) ys rewrite splitAt-++ xs ys = refl

-- Reshaping to one axis and back loses nothing.
unflatten-flatten : ∀ {A} m n (t : Tensor (m ∷ n ∷ []) A) → unflatten m n (flatten t) ≡ t
unflatten-flatten zero    n []           = refl
unflatten-flatten (suc m) n (row ∷ rows) rewrite splitAt-++ row (flatten rows) =
  cong (row ∷_) (unflatten-flatten m n rows)

-- A 2 × 3 example.
grid : Tensor (2 ∷ 3 ∷ []) Nat
grid = (1 ∷ 2 ∷ 3 ∷ []) ∷ (4 ∷ 5 ∷ 6 ∷ []) ∷ []

columns : transpose grid ≡ (1 ∷ 4 ∷ []) ∷ (2 ∷ 5 ∷ []) ∷ (3 ∷ 6 ∷ []) ∷ []
columns = refl

doubled : flatten (zipWithT (2 ∷ 3 ∷ []) _+_ grid grid) ≡ 2 ∷ 4 ∷ 6 ∷ 8 ∷ 10 ∷ 12 ∷ []
doubled = refl
