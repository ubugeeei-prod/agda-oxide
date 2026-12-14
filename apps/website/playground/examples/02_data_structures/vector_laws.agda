module vector_laws where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality and arithmetic

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

-- Exchange the middle terms of a sum of four.
+-interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-interchange a b c d =
  trans (+-assoc a b (c + d))
   (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
          (sym (+-assoc a c (b + d))))

------------------------------------------------------------------------
-- Length-indexed vectors

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

infixr 4 _,_

-- The structural operations. Their types say that the lengths match.
map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C : Set} {n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

zip : ∀ {A B : Set} {n} → Vec A n → Vec B n → Vec (A × B) n
zip = zipWith _,_

unzip : ∀ {A B : Set} {n} → Vec (A × B) n → Vec A n × Vec B n
unzip []             = [] , []
unzip ((x , y) ∷ ps) with unzip ps
... | xs , ys = (x ∷ xs) , (y ∷ ys)

replicate : ∀ {A : Set} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

lookup : ∀ {A : Set} {n} → Vec A n → Fin n → A
lookup (x ∷ xs) zero    = x
lookup (x ∷ xs) (suc i) = lookup xs i

foldr : ∀ {A B : Set} {n} → (A → B → B) → B → Vec A n → B
foldr f e []       = e
foldr f e (x ∷ xs) = f x (foldr f e xs)

sum : ∀ {n} → Vec Nat n → Nat
sum = foldr _+_ 0

------------------------------------------------------------------------
-- Functor laws

module _ {A : Set} where

  map-id : ∀ {n} (xs : Vec A n) → map (λ x → x) xs ≡ xs
  map-id []       = refl
  map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  map-cong : ∀ {B : Set} {n} {f g : A → B} → (∀ x → f x ≡ g x) → (xs : Vec A n) → map f xs ≡ map g xs
  map-cong h []       = refl
  map-cong h (x ∷ xs) = cong₂ _∷_ (h x) (map-cong h xs)

map-∘ : ∀ {A B C : Set} {n} (g : B → C) (f : A → B) (xs : Vec A n) →
        map (λ x → g (f x)) xs ≡ map g (map f xs)
map-∘ g f []       = refl
map-∘ g f (x ∷ xs) = cong (g (f x) ∷_) (map-∘ g f xs)

------------------------------------------------------------------------
-- Applicative laws: `replicate` is pure and pointwise application is ⊛

module _ {n : Nat} where

  pure : ∀ {A : Set} → A → Vec A n
  pure = replicate n

  infixl 5 _⊛_

  _⊛_ : ∀ {A B : Set} → Vec (A → B) n → Vec A n → Vec B n
  fs ⊛ xs = zipWith (λ f x → f x) fs xs

⊛-identity : ∀ {A : Set} {n} (xs : Vec A n) → pure (λ x → x) ⊛ xs ≡ xs
⊛-identity []       = refl
⊛-identity (x ∷ xs) = cong (x ∷_) (⊛-identity xs)

⊛-homomorphism : ∀ {A B : Set} n (f : A → B) (x : A) → pure {n} f ⊛ pure x ≡ pure (f x)
⊛-homomorphism zero    f x = refl
⊛-homomorphism (suc n) f x = cong (f x ∷_) (⊛-homomorphism n f x)

⊛-interchange : ∀ {A B : Set} {n} (fs : Vec (A → B) n) (y : A) →
                fs ⊛ pure y ≡ pure (λ f → f y) ⊛ fs
⊛-interchange []       y = refl
⊛-interchange (f ∷ fs) y = cong (f y ∷_) (⊛-interchange fs y)

⊛-composition : ∀ {A B C : Set} {n} (gs : Vec (B → C) n) (fs : Vec (A → B) n) (xs : Vec A n) →
                pure (λ g f x → g (f x)) ⊛ gs ⊛ fs ⊛ xs ≡ gs ⊛ (fs ⊛ xs)
⊛-composition []       []       []       = refl
⊛-composition (g ∷ gs) (f ∷ fs) (x ∷ xs) = cong (g (f x) ∷_) (⊛-composition gs fs xs)

-- Map and zipWith are the applicative structure in disguise.
map-is-⊛ : ∀ {A B : Set} {n} (f : A → B) (xs : Vec A n) → map f xs ≡ pure f ⊛ xs
map-is-⊛ f []       = refl
map-is-⊛ f (x ∷ xs) = cong (f x ∷_) (map-is-⊛ f xs)

zipWith-is-⊛ : ∀ {A B C : Set} {n} (f : A → B → C) (xs : Vec A n) ys →
               zipWith f xs ys ≡ pure f ⊛ xs ⊛ ys
zipWith-is-⊛ f []       []       = refl
zipWith-is-⊛ f (x ∷ xs) (y ∷ ys) = cong (f x y ∷_) (zipWith-is-⊛ f xs ys)

------------------------------------------------------------------------
-- Lookup is natural in every operation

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
-- Zipping

-- Mapping over both inputs of zipWith fuses into the combining function,
-- and mapping over the output fuses as well.
zipWith-map : ∀ {A B C D E : Set} {n} (f : C → D → E) (g : A → C) (h : B → D) xs ys →
              zipWith f (map g xs) (map h ys) ≡ zipWith {n = n} (λ x y → f (g x) (h y)) xs ys
zipWith-map f g h []       []       = refl
zipWith-map f g h (x ∷ xs) (y ∷ ys) = cong (f (g x) (h y) ∷_) (zipWith-map f g h xs ys)

map-zipWith : ∀ {A B C D : Set} {n} (g : C → D) (f : A → B → C) xs ys →
              map g (zipWith f xs ys) ≡ zipWith {n = n} (λ x y → g (f x y)) xs ys
map-zipWith g f []       []       = refl
map-zipWith g f (x ∷ xs) (y ∷ ys) = cong (g (f x y) ∷_) (map-zipWith g f xs ys)

-- Pointwise operations inherit commutativity and associativity.
zipWith-comm : ∀ {A B : Set} {n} (f : A → A → B) → (∀ x y → f x y ≡ f y x) →
               (xs ys : Vec A n) → zipWith f xs ys ≡ zipWith f ys xs
zipWith-comm f comm []       []       = refl
zipWith-comm f comm (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (comm x y) (zipWith-comm f comm xs ys)

zipWith-assoc : ∀ {A : Set} {n} (f : A → A → A) → (∀ x y z → f (f x y) z ≡ f x (f y z)) →
                (xs ys zs : Vec A n) → zipWith f (zipWith f xs ys) zs ≡ zipWith f xs (zipWith f ys zs)
zipWith-assoc f assoc []       []       []       = refl
zipWith-assoc f assoc (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  cong₂ _∷_ (assoc x y z) (zipWith-assoc f assoc xs ys zs)

-- A replicated vector acts as a constant.
map-replicate : ∀ {A B : Set} n (f : A → B) (x : A) → map f (replicate n x) ≡ replicate n (f x)
map-replicate zero    f x = refl
map-replicate (suc n) f x = cong (f x ∷_) (map-replicate n f x)

zipWith-replicate : ∀ {A B C : Set} {n} (f : A → B → C) (x : A) (ys : Vec B n) →
                    zipWith f (replicate n x) ys ≡ map (f x) ys
zipWith-replicate f x []       = refl
zipWith-replicate f x (y ∷ ys) = cong (f x y ∷_) (zipWith-replicate f x ys)

-- Zip and unzip are mutually inverse.
unzip-zip : ∀ {A B : Set} {n} (xs : Vec A n) (ys : Vec B n) → unzip (zip xs ys) ≡ (xs , ys)
unzip-zip []       []       = refl
unzip-zip (x ∷ xs) (y ∷ ys) rewrite unzip-zip xs ys = refl

zip-unzip : ∀ {A B : Set} {n} (ps : Vec (A × B) n) →
            zip (_×_.fst (unzip ps)) (_×_.snd (unzip ps)) ≡ ps
zip-unzip []             = refl
zip-unzip ((x , y) ∷ ps) with unzip ps | zip-unzip ps
... | xs , ys | eq = cong ((x , y) ∷_) eq

------------------------------------------------------------------------
-- Folds

-- Folding after mapping folds with the composite.
foldr-map : ∀ {A B C : Set} {n} (f : B → C → C) (g : A → B) e (xs : Vec A n) →
            foldr f e (map g xs) ≡ foldr (λ x → f (g x)) e xs
foldr-map f g e []       = refl
foldr-map f g e (x ∷ xs) = cong (f (g x)) (foldr-map f g e xs)

-- Fusion: a function that commutes with the step commutes with the fold.
foldr-fusion : ∀ {A B C : Set} {n} (h : B → C) {f : A → B → B} {g : A → C → C} {e} →
               (∀ x y → h (f x y) ≡ g x (h y)) → (xs : Vec A n) → h (foldr f e xs) ≡ foldr g (h e) xs
foldr-fusion h step []       = refl
foldr-fusion h {g = g} step (x ∷ xs) = trans (step x _) (cong (g x) (foldr-fusion h step xs))

-- The sum of a pointwise sum is the sum of the sums.
sum-zipWith : ∀ {n} (xs ys : Vec Nat n) → sum (zipWith _+_ xs ys) ≡ sum xs + sum ys
sum-zipWith []       []       = refl
sum-zipWith (x ∷ xs) (y ∷ ys) =
  trans (cong ((x + y) +_) (sum-zipWith xs ys)) (+-interchange x y (sum xs) (sum ys))

sum-replicate : ∀ n x → sum (replicate n x) ≡ n * x
sum-replicate zero    x = refl
sum-replicate (suc n) x = cong (x +_) (sum-replicate n x)

-- Summing a scaled vector scales the sum: a consequence of fusion.
*-distribˡ-+ : ∀ k m n → k * (m + n) ≡ k * m + k * n
*-distribˡ-+ zero    m n = refl
*-distribˡ-+ (suc k) m n =
  trans (cong ((m + n) +_) (*-distribˡ-+ k m n)) (+-interchange m n (k * m) (k * n))

*-zeroʳ : ∀ k → k * zero ≡ zero
*-zeroʳ zero    = refl
*-zeroʳ (suc k) = *-zeroʳ k

sum-scale : ∀ {n} k (xs : Vec Nat n) → sum (map (k *_) xs) ≡ k * sum xs
sum-scale k xs =
  trans (foldr-map _+_ (k *_) 0 xs)
        (sym (trans (foldr-fusion (k *_) {g = λ x y → k * x + y} (λ x y → *-distribˡ-+ k x y) xs)
                    (cong (λ z → foldr (λ x y → k * x + y) z xs) (*-zeroʳ k))))

------------------------------------------------------------------------
-- Examples

v : Vec Nat 3
v = 1 ∷ 2 ∷ 3 ∷ []

sums : zipWith _+_ v (map suc (10 ∷ 20 ∷ 30 ∷ [])) ≡ 12 ∷ 23 ∷ 34 ∷ []
sums = refl

applied : (suc ∷ (λ n → n * n) ∷ (λ n → n + n) ∷ []) ⊛ v ≡ 2 ∷ 4 ∷ 6 ∷ []
applied = refl

six : sum v ≡ 6
six = refl

thirty : sum (map (5 *_) v) ≡ 5 * sum v
thirty = sum-scale 5 v
