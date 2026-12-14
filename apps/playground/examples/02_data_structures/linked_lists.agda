module linked_lists where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Logic, equality and the naturals

data ⊥ : Set where

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

infixr 4 _,_
infixr 2 _×_
infixr 1 _⊎_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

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

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

_⊓_ : Nat → Nat → Nat
zero  ⊓ n     = zero
suc m ⊓ zero  = zero
suc m ⊓ suc n = suc (m ⊓ n)

------------------------------------------------------------------------
-- Operations on singly linked lists

module _ {A : Set} where

  infixr 5 _++_

  _++_ : List A → List A → List A
  []       ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  length : List A → Nat
  length []       = zero
  length (_ ∷ xs) = suc (length xs)

  -- Naive reversal appends each head at the end: quadratic time.
  reverse : List A → List A
  reverse []       = []
  reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

  -- Reversal with an accumulator: linear time.
  revOnto : List A → List A → List A
  revOnto []       acc = acc
  revOnto (x ∷ xs) acc = revOnto xs (x ∷ acc)

  fastReverse : List A → List A
  fastReverse xs = revOnto xs []

  filter : (A → Bool) → List A → List A
  filter p [] = []
  filter p (x ∷ xs) with p x
  ... | true  = x ∷ filter p xs
  ... | false = filter p xs

  take drop : Nat → List A → List A
  take zero    xs       = []
  take (suc n) []       = []
  take (suc n) (x ∷ xs) = x ∷ take n xs
  drop zero    xs       = xs
  drop (suc n) []       = []
  drop (suc n) (x ∷ xs) = drop n xs

  splitAt : Nat → List A → List A × List A
  splitAt zero    xs       = [] , xs
  splitAt (suc n) []       = [] , []
  splitAt (suc n) (x ∷ xs) with splitAt n xs
  ... | ys , zs = (x ∷ ys) , zs

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

foldr : ∀ {A B : Set} → (A → B → B) → B → List A → B
foldr f e []       = e
foldr f e (x ∷ xs) = f x (foldr f e xs)

foldl : ∀ {A B : Set} → (B → A → B) → B → List A → B
foldl f e []       = e
foldl f e (x ∷ xs) = foldl f (f e x) xs

------------------------------------------------------------------------
-- Append: a monoid, and length turns it into addition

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

------------------------------------------------------------------------
-- Map: a functor

map-id : ∀ {A : Set} (xs : List A) → map (λ x → x) xs ≡ xs
map-id []       = refl
map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

map-∘ : ∀ {A B C : Set} (g : B → C) (f : A → B) xs → map (λ x → g (f x)) xs ≡ map g (map f xs)
map-∘ g f []       = refl
map-∘ g f (x ∷ xs) = cong (g (f x) ∷_) (map-∘ g f xs)

map-++ : ∀ {A B : Set} (f : A → B) xs ys → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

length-map : ∀ {A B : Set} (f : A → B) xs → length (map f xs) ≡ length xs
length-map f []       = refl
length-map f (x ∷ xs) = cong suc (length-map f xs)

------------------------------------------------------------------------
-- Folds

foldr-++ : ∀ {A B : Set} (f : A → B → B) e xs ys →
           foldr f e (xs ++ ys) ≡ foldr f (foldr f e ys) xs
foldr-++ f e []       ys = refl
foldr-++ f e (x ∷ xs) ys = cong (f x) (foldr-++ f e xs ys)

-- Map and length are folds.
map-is-foldr : ∀ {A B : Set} (f : A → B) xs → map f xs ≡ foldr (λ x ys → f x ∷ ys) [] xs
map-is-foldr f []       = refl
map-is-foldr f (x ∷ xs) = cong (f x ∷_) (map-is-foldr f xs)

-- Fusion: a function that commutes with the step commutes with the fold.
foldr-fusion : ∀ {A B C : Set} (h : B → C) {f : A → B → B} {g : A → C → C} {e} →
               (∀ x y → h (f x y) ≡ g x (h y)) → ∀ xs → h (foldr f e xs) ≡ foldr g (h e) xs
foldr-fusion h step []       = refl
foldr-fusion h {g = g} step (x ∷ xs) = trans (step x _) (cong (g x) (foldr-fusion h step xs))

foldl-++ : ∀ {A B : Set} (f : B → A → B) e xs ys →
           foldl f e (xs ++ ys) ≡ foldl f (foldl f e xs) ys
foldl-++ f e []       ys = refl
foldl-++ f e (x ∷ xs) ys = foldl-++ f (f e x) xs ys

-- A left fold is a right fold that builds a function of the accumulator.
foldl-via-foldr : ∀ {A B : Set} (f : B → A → B) e xs →
                  foldl f e xs ≡ foldr (λ x k a → k (f a x)) (λ a → a) xs e
foldl-via-foldr f e []       = refl
foldl-via-foldr f e (x ∷ xs) = foldl-via-foldr f (f e x) xs

------------------------------------------------------------------------
-- Reversal

module _ {A : Set} where

  -- Reversal is an anti-homomorphism: it swaps the order of the pieces.
  reverse-++ : (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
  reverse-++ []       ys = sym (++-identityʳ (reverse ys))
  reverse-++ (x ∷ xs) ys =
    trans (cong (_++ (x ∷ [])) (reverse-++ xs ys))
          (++-assoc (reverse ys) (reverse xs) (x ∷ []))

  reverse-involutive : (xs : List A) → reverse (reverse xs) ≡ xs
  reverse-involutive []       = refl
  reverse-involutive (x ∷ xs) =
    trans (reverse-++ (reverse xs) (x ∷ [])) (cong (x ∷_) (reverse-involutive xs))

  length-reverse : (xs : List A) → length (reverse xs) ≡ length xs
  length-reverse []       = refl
  length-reverse (x ∷ xs) =
    trans (length-++ (reverse xs) (x ∷ []))
          (trans (+-comm (length (reverse xs)) 1) (cong suc (length-reverse xs)))

  -- The accumulator holds the reversed prefix, so the fast version agrees.
  revOnto-spec : (xs acc : List A) → revOnto xs acc ≡ reverse xs ++ acc
  revOnto-spec []       acc = refl
  revOnto-spec (x ∷ xs) acc =
    trans (revOnto-spec xs (x ∷ acc)) (sym (++-assoc (reverse xs) (x ∷ []) acc))

  fastReverse-correct : (xs : List A) → fastReverse xs ≡ reverse xs
  fastReverse-correct xs = trans (revOnto-spec xs []) (++-identityʳ (reverse xs))

  -- Fast reversal is a left fold.
  fastReverse-is-foldl : (xs : List A) → fastReverse xs ≡ foldl (λ acc x → x ∷ acc) [] xs
  fastReverse-is-foldl xs = go xs []
    where
    go : (xs acc : List A) → revOnto xs acc ≡ foldl (λ acc x → x ∷ acc) acc xs
    go []       acc = refl
    go (x ∷ xs) acc = go xs (x ∷ acc)

map-reverse : ∀ {A B : Set} (f : A → B) xs → map f (reverse xs) ≡ reverse (map f xs)
map-reverse f []       = refl
map-reverse f (x ∷ xs) = trans (map-++ f (reverse xs) (x ∷ [])) (cong (_++ (f x ∷ [])) (map-reverse f xs))

------------------------------------------------------------------------
-- Filtering

module _ {A : Set} (p : A → Bool) where

  filter-++ : (xs ys : List A) → filter p (xs ++ ys) ≡ filter p xs ++ filter p ys
  filter-++ []       ys = refl
  filter-++ (x ∷ xs) ys with p x
  ... | true  = cong (x ∷_) (filter-++ xs ys)
  ... | false = filter-++ xs ys

  length-filter : (xs : List A) → length (filter p xs) ≤ length xs
  length-filter []       = z≤n
  length-filter (x ∷ xs) with p x
  ... | true  = s≤s (length-filter xs)
  ... | false = ≤-step (length-filter xs)

  filter-idem : (xs : List A) → filter p (filter p xs) ≡ filter p xs
  filter-idem []       = refl
  filter-idem (x ∷ xs) with p x in eq
  ... | true  rewrite eq = cong (x ∷_) (filter-idem xs)
  ... | false = filter-idem xs

------------------------------------------------------------------------
-- Taking, dropping and splitting

module _ {A : Set} where

  take++drop : (n : Nat) (xs : List A) → take n xs ++ drop n xs ≡ xs
  take++drop zero    xs       = refl
  take++drop (suc n) []       = refl
  take++drop (suc n) (x ∷ xs) = cong (x ∷_) (take++drop n xs)

  splitAt-take-drop : (n : Nat) (xs : List A) → splitAt n xs ≡ (take n xs , drop n xs)
  splitAt-take-drop zero    xs       = refl
  splitAt-take-drop (suc n) []       = refl
  splitAt-take-drop (suc n) (x ∷ xs) rewrite splitAt-take-drop n xs = refl

  length-take : (n : Nat) (xs : List A) → length (take n xs) ≡ n ⊓ length xs
  length-take zero    xs       = refl
  length-take (suc n) []       = refl
  length-take (suc n) (x ∷ xs) = cong suc (length-take n xs)

  length-drop : (n : Nat) (xs : List A) → length (drop n xs) ≡ length xs - n
  length-drop zero    xs       = refl
  length-drop (suc n) []       = refl
  length-drop (suc n) (x ∷ xs) = length-drop n xs

  take-++ : (xs ys : List A) → take (length xs) (xs ++ ys) ≡ xs
  take-++ []       ys = refl
  take-++ (x ∷ xs) ys = cong (x ∷_) (take-++ xs ys)

  drop-++ : (xs ys : List A) → drop (length xs) (xs ++ ys) ≡ ys
  drop-++ []       ys = refl
  drop-++ (x ∷ xs) ys = drop-++ xs ys

------------------------------------------------------------------------
-- Membership

infix 4 _∈_

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

module _ {A : Set} where

  ∈-++ˡ : ∀ {x : A} {xs ys} → x ∈ xs → x ∈ xs ++ ys
  ∈-++ˡ here      = here
  ∈-++ˡ (there p) = there (∈-++ˡ p)

  ∈-++ʳ : ∀ {x : A} xs {ys} → x ∈ ys → x ∈ xs ++ ys
  ∈-++ʳ []       p = p
  ∈-++ʳ (_ ∷ xs) p = there (∈-++ʳ xs p)

  -- Membership in an append is membership in one of the two parts.
  ∈-++⁻ : ∀ {x : A} xs {ys} → x ∈ xs ++ ys → x ∈ xs ⊎ x ∈ ys
  ∈-++⁻ []       p         = inj₂ p
  ∈-++⁻ (_ ∷ xs) here      = inj₁ here
  ∈-++⁻ (_ ∷ xs) (there p) with ∈-++⁻ xs p
  ... | inj₁ q = inj₁ (there q)
  ... | inj₂ q = inj₂ q

  -- Reversal keeps every element.
  ∈-reverse : ∀ {x : A} {xs} → x ∈ xs → x ∈ reverse xs
  ∈-reverse {xs = y ∷ ys} here      = ∈-++ʳ (reverse ys) here
  ∈-reverse {xs = y ∷ ys} (there p) = ∈-++ˡ (∈-reverse p)

  -- An element survives filtering exactly when it is in the list and
  -- satisfies the predicate.
  ∈-filter⁻ : ∀ (p : A → Bool) {x} xs → x ∈ filter p xs → (x ∈ xs) × (p x ≡ true)
  ∈-filter⁻ p (y ∷ ys) q with p y in eq
  ∈-filter⁻ p (y ∷ ys) here      | true = here , eq
  ∈-filter⁻ p (y ∷ ys) (there q) | true with ∈-filter⁻ p ys q
  ... | m , e = there m , e
  ∈-filter⁻ p (y ∷ ys) q | false with ∈-filter⁻ p ys q
  ... | m , e = there m , e

  ∈-filter⁺ : ∀ (p : A → Bool) {x xs} → x ∈ xs → p x ≡ true → x ∈ filter p xs
  ∈-filter⁺ p {x} {.x ∷ ys} here e rewrite e = here
  ∈-filter⁺ p {x} {y ∷ ys} (there m) e with p y
  ... | true  = there (∈-filter⁺ p m e)
  ... | false = ∈-filter⁺ p m e

∈-map⁺ : ∀ {A B : Set} (f : A → B) {x xs} → x ∈ xs → f x ∈ map f xs
∈-map⁺ f here      = here
∈-map⁺ f (there p) = there (∈-map⁺ f p)

-- Every element of a mapped list is the image of an element.
∈-map⁻ : ∀ {A B : Set} (f : A → B) {y} xs → y ∈ map f xs → Σ A (λ x → (x ∈ xs) × (y ≡ f x))
∈-map⁻ f (x ∷ xs) here      = x , here , refl
∈-map⁻ f (x ∷ xs) (there p) with ∈-map⁻ f xs p
... | x′ , q , e = x′ , there q , e

------------------------------------------------------------------------
-- Examples

even : Nat → Bool
even zero          = true
even (suc zero)    = false
even (suc (suc n)) = even n

reversed : fastReverse (1 ∷ 2 ∷ 3 ∷ []) ≡ 3 ∷ 2 ∷ 1 ∷ []
reversed = refl

evens : filter even (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ 2 ∷ 4 ∷ []
evens = refl

split : splitAt 2 (1 ∷ 2 ∷ 3 ∷ []) ≡ ((1 ∷ 2 ∷ []) , (3 ∷ []))
split = refl

sums : foldl _+_ 0 (1 ∷ 2 ∷ 3 ∷ []) ≡ foldr _+_ 0 (1 ∷ 2 ∷ 3 ∷ [])
sums = refl

three-is-in : 3 ∈ reverse (1 ∷ 2 ∷ 3 ∷ [])
three-is-in = ∈-reverse {xs = 1 ∷ 2 ∷ 3 ∷ []} (there (there here))
