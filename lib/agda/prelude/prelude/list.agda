{-# OPTIONS --safe --without-K #-}

-- Lists, their membership and quantifier predicates, and the facts about
-- concatenation and mapping that structural proofs need.
module prelude.list where

open import Agda.Builtin.Bool using (Bool; true; false)
open import prelude.bool using (_∧_; _∨_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List public using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Primitive using (_⊔_)
open import prelude.equality using (cong)
open import prelude.logic using (_⊎_; inj₁; inj₂; _×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)

infixr 5 _++_

_++_ : ∀ {a} {A : Set a} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

[_] : ∀ {a} {A : Set a} → A → List A
[ x ] = x ∷ []

map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

foldr : ∀ {a b} {A : Set a} {B : Set b} → (A → B → B) → B → List A → B
foldr f z [] = z
foldr f z (x ∷ xs) = f x (foldr f z xs)

foldl : ∀ {a b} {A : Set a} {B : Set b} → (B → A → B) → B → List A → B
foldl f z [] = z
foldl f z (x ∷ xs) = foldl f (f z x) xs

length : ∀ {a} {A : Set a} → List A → ℕ
length [] = zero
length (x ∷ xs) = suc (length xs)

-- Reversal in linear time.
reverse : ∀ {a} {A : Set a} → List A → List A
reverse = foldl (λ acc x → x ∷ acc) []

concat : ∀ {a} {A : Set a} → List (List A) → List A
concat [] = []
concat (xs ∷ xss) = xs ++ concat xss

concat-map : ∀ {a b} {A : Set a} {B : Set b} → (A → List B) → List A → List B
concat-map f [] = []
concat-map f (x ∷ xs) = f x ++ concat-map f xs

filter : ∀ {a} {A : Set a} → (A → Bool) → List A → List A
filter p [] = []
filter p (x ∷ xs) with p x
... | true = x ∷ filter p xs
... | false = filter p xs

take : ∀ {a} {A : Set a} → ℕ → List A → List A
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

drop : ∀ {a} {A : Set a} → ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

replicate : ∀ {a} {A : Set a} → ℕ → A → List A
replicate zero x = []
replicate (suc n) x = x ∷ replicate n x

all : ∀ {a} {A : Set a} → (A → Bool) → List A → Bool
all p [] = true
all p (x ∷ xs) = p x ∧ all p xs

any : ∀ {a} {A : Set a} → (A → Bool) → List A → Bool
any p [] = false
any p (x ∷ xs) = p x ∨ any p xs

-- Split a list at the first element that satisfies a test.
break : ∀ {a} {A : Set a} → (A → Bool) → List A → List A × List A
break p [] = [] , []
break p (x ∷ xs) with p x
... | true = [] , x ∷ xs
... | false with break p xs
...   | ys , zs = x ∷ ys , zs

------------------------------------------------------------------------
-- Predicates over the elements

data All {a p} {A : Set a} (P : A → Set p) : List A → Set (a ⊔ p) where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

data Any {a p} {A : Set a} (P : A → Set p) : List A → Set (a ⊔ p) where
  here : ∀ {x xs} → P x → Any P (x ∷ xs)
  there : ∀ {x xs} → Any P xs → Any P (x ∷ xs)

infix 4 _∈_

_∈_ : ∀ {a} {A : Set a} → A → List A → Set a
x ∈ xs = Any (x ≡_) xs

All-++ : ∀ {a p} {A : Set a} {P : A → Set p} {xs ys : List A} →
  All P xs → All P ys → All P (xs ++ ys)
All-++ [] q = q
All-++ (p ∷ ps) q = p ∷ All-++ ps q

-- The two halves of a property of a concatenation.
All-++⁻ : ∀ {a p} {A : Set a} {P : A → Set p} xs {ys : List A} →
  All P (xs ++ ys) → All P xs × All P ys
All-++⁻ [] q = [] , q
All-++⁻ {P = P} (x ∷ xs) {ys} (q ∷ qs) = split (All-++⁻ xs qs)
  where
  split : All P xs × All P ys → All P (x ∷ xs) × All P ys
  split (l , r) = (q ∷ l) , r

All-concat : ∀ {a p} {A : Set a} {P : A → Set p} {xss : List (List A)} →
  All (All P) xss → All P (concat xss)
All-concat [] = []
All-concat (p ∷ ps) = All-++ p (All-concat ps)

All-map : ∀ {a b p} {A : Set a} {B : Set b} {P : B → Set p}
  {f : A → B} {xs : List A} → All (λ x → P (f x)) xs → All P (map f xs)
All-map [] = []
All-map (p ∷ ps) = p ∷ All-map ps

All-weaken : ∀ {a p q} {A : Set a} {P : A → Set p} {Q : A → Set q} →
  (∀ {x} → P x → Q x) → ∀ {xs} → All P xs → All Q xs
All-weaken f [] = []
All-weaken f (p ∷ ps) = f p ∷ All-weaken f ps

-- Every element of a list satisfies what every element satisfies.
All-∈ : ∀ {a p} {A : Set a} {P : A → Set p} {x xs} → All P xs → x ∈ xs → P x
All-∈ (p ∷ ps) (here refl) = p
All-∈ (p ∷ ps) (there i) = All-∈ ps i

∈-++ˡ : ∀ {a} {A : Set a} {x : A} {xs ys} → x ∈ xs → x ∈ xs ++ ys
∈-++ˡ (here p) = here p
∈-++ˡ (there i) = there (∈-++ˡ i)

∈-++ʳ : ∀ {a} {A : Set a} {x : A} xs {ys} → x ∈ ys → x ∈ xs ++ ys
∈-++ʳ [] i = i
∈-++ʳ (y ∷ xs) i = there (∈-++ʳ xs i)

∈-++ : ∀ {a} {A : Set a} {x : A} xs {ys} → x ∈ xs ++ ys → x ∈ xs ⊎ x ∈ ys
∈-++ [] i = inj₂ i
∈-++ (y ∷ xs) (here p) = inj₁ (here p)
∈-++ (y ∷ xs) (there i) with ∈-++ xs i
... | inj₁ j = inj₁ (there j)
... | inj₂ j = inj₂ j

∈-map : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x xs} →
  x ∈ xs → f x ∈ map f xs
∈-map f (here refl) = here refl
∈-map f (there i) = there (∈-map f i)

------------------------------------------------------------------------
-- Concatenation and length

++-identityʳ : ∀ {a} {A : Set a} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ {a} {A : Set a} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

length-++ : ∀ {a} {A : Set a} (xs ys : List A) →
  length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

map-++ : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) (xs ys : List A) →
  map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f [] ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

------------------------------------------------------------------------
-- Lookup in association lists

lookup-by : ∀ {a b} {K : Set a} {V : Set b} →
  (K → K → Bool) → K → List (K × V) → Maybe V
lookup-by eq k [] = nothing
lookup-by eq k ((k′ , v) ∷ kvs) with eq k k′
... | true = just v
... | false = lookup-by eq k kvs
