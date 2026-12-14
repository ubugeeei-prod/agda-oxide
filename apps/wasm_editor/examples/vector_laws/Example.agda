module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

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

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

-- The structural operations on vectors. Their types say that the lengths match.
map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

zip : ∀ {A B n} → Vec A n → Vec B n → Vec (A × B) n
zip = zipWith _,_

replicate : ∀ {A} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ xs) zero    = x
lookup (x ∷ xs) (suc i) = lookup xs i

-- Functor laws: map preserves identities and composition.
map-id : ∀ {A n} (xs : Vec A n) → map (λ x → x) xs ≡ xs
map-id []       = refl
map-id (x ∷ xs) = cong₂ _∷_ refl (map-id xs)

map-∘ : ∀ {A B C n} (g : B → C) (f : A → B) (xs : Vec A n) →
        map g (map f xs) ≡ map (λ x → g (f x)) xs
map-∘ g f []       = refl
map-∘ g f (x ∷ xs) = cong₂ _∷_ refl (map-∘ g f xs)

-- Lookup is natural: looking up after mapping maps the looked-up element.
lookup-map : ∀ {A B n} (f : A → B) (xs : Vec A n) (i : Fin n) →
             lookup (map f xs) i ≡ f (lookup xs i)
lookup-map f (x ∷ xs) zero    = refl
lookup-map f (x ∷ xs) (suc i) = lookup-map f xs i

lookup-zipWith : ∀ {A B C n} (f : A → B → C) (xs : Vec A n) (ys : Vec B n) (i : Fin n) →
                 lookup (zipWith f xs ys) i ≡ f (lookup xs i) (lookup ys i)
lookup-zipWith f (x ∷ xs) (y ∷ ys) zero    = refl
lookup-zipWith f (x ∷ xs) (y ∷ ys) (suc i) = lookup-zipWith f xs ys i

-- Mapping over both inputs of zipWith can be fused into the combining function.
zipWith-map : ∀ {A B C D E n} (f : C → D → E) (g : A → C) (h : B → D)
              (xs : Vec A n) (ys : Vec B n) →
              zipWith f (map g xs) (map h ys) ≡ zipWith (λ x y → f (g x) (h y)) xs ys
zipWith-map f g h []       []       = refl
zipWith-map f g h (x ∷ xs) (y ∷ ys) = cong₂ _∷_ refl (zipWith-map f g h xs ys)

-- Swapping the arguments of a commutative operation does not change zipWith.
zipWith-comm : ∀ {A B n} (f : A → A → B) → (∀ x y → f x y ≡ f y x) →
               (xs ys : Vec A n) → zipWith f xs ys ≡ zipWith f ys xs
zipWith-comm f comm []       []       = refl
zipWith-comm f comm (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (comm x y) (zipWith-comm f comm xs ys)

-- A replicated vector is a constant: mapping it, zipping with it, reading it.
map-replicate : ∀ {A B} n (f : A → B) (x : A) → map f (replicate n x) ≡ replicate n (f x)
map-replicate zero    f x = refl
map-replicate (suc n) f x = cong₂ _∷_ refl (map-replicate n f x)

zipWith-replicate : ∀ {A B C n} (f : A → B → C) (x : A) (ys : Vec B n) →
                    zipWith f (replicate n x) ys ≡ map (f x) ys
zipWith-replicate f x []       = refl
zipWith-replicate f x (y ∷ ys) = cong₂ _∷_ refl (zipWith-replicate f x ys)

lookup-replicate : ∀ {A n} (x : A) (i : Fin n) → lookup (replicate n x) i ≡ x
lookup-replicate x zero    = refl
lookup-replicate x (suc i) = lookup-replicate x i

-- Unzipping a zipped pair of vectors gives both vectors back.
unzip : ∀ {A B n} → Vec (A × B) n → Vec A n × Vec B n
unzip []             = [] , []
unzip ((x , y) ∷ ps) with unzip ps
... | xs , ys = (x ∷ xs) , (y ∷ ys)

unzip-zip : ∀ {A B n} (xs : Vec A n) (ys : Vec B n) → unzip (zip xs ys) ≡ (xs , ys)
unzip-zip []       []       = refl
unzip-zip (x ∷ xs) (y ∷ ys) with unzip (zip xs ys) | unzip-zip xs ys
... | .xs , .ys | refl = refl

-- A pointwise sum computes as expected.
sums : zipWith _+_ (1 ∷ 2 ∷ 3 ∷ []) (map suc (10 ∷ 20 ∷ 30 ∷ [])) ≡ 12 ∷ 23 ∷ 34 ∷ []
sums = refl
