module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Logic and equality

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

⊥-elim : ∀ {B : Set} → ⊥ → B
⊥-elim ()

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

------------------------------------------------------------------------
-- Indices and arrays

-- Fin n has exactly n elements: the valid indices of an array of size n.
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

-- Indices have decidable equality.
_≟_ : ∀ {n} (i j : Fin n) → Dec (i ≡ j)
zero  ≟ zero  = yes refl
zero  ≟ suc j = no (λ ())
suc i ≟ zero  = no (λ ())
suc i ≟ suc j with i ≟ j
... | yes refl = yes refl
... | no ne    = no (λ { refl → ne refl })

-- An array of n elements is a length-indexed vector.
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

module _ {A : Set} where

  infixl 6 _[_] _[_]≔_

  -- Reading is total: an index can never be out of bounds.
  _[_] : ∀ {n} → Vec A n → Fin n → A
  (x ∷ xs) [ zero  ] = x
  (x ∷ xs) [ suc i ] = xs [ i ]

  -- Writing replaces one element and keeps the size.
  _[_]≔_ : ∀ {n} → Vec A n → Fin n → A → Vec A n
  (x ∷ xs) [ zero  ]≔ y = y ∷ xs
  (x ∷ xs) [ suc i ]≔ y = x ∷ (xs [ i ]≔ y)

  -- Exchange the elements at two indices.
  swap : ∀ {n} → Fin n → Fin n → Vec A n → Vec A n
  swap i j xs = (xs [ i ]≔ (xs [ j ])) [ j ]≔ (xs [ i ])

  replicate : ∀ n → A → Vec A n
  replicate zero    x = []
  replicate (suc n) x = x ∷ replicate n x

  -- Build an array from a function on its indices.
  tabulate : ∀ n → (Fin n → A) → Vec A n
  tabulate zero    f = []
  tabulate (suc n) f = f zero ∷ tabulate n (λ i → f (suc i))

  -- Growing and shrinking at an index.
  insertAt : ∀ {n} → Vec A n → Fin (suc n) → A → Vec A (suc n)
  insertAt xs       zero    x = x ∷ xs
  insertAt (y ∷ xs) (suc i) x = y ∷ insertAt xs i x

  removeAt : ∀ {n} → Vec A (suc n) → Fin (suc n) → Vec A n
  removeAt (x ∷ xs)           zero    = xs
  removeAt {suc n} (x ∷ xs)   (suc i) = x ∷ removeAt xs i

map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C : Set} {n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

-- All indices in order: the identity array.
allFin : ∀ n → Vec (Fin n) n
allFin n = tabulate n (λ i → i)

------------------------------------------------------------------------
-- Extensionality: an array is determined by what it holds at each index

module _ {A : Set} where

  ext : ∀ {n} (xs ys : Vec A n) → (∀ i → xs [ i ] ≡ ys [ i ]) → xs ≡ ys
  ext []       []       h = refl
  ext (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h zero) (ext xs ys (λ i → h (suc i)))

  ----------------------------------------------------------------------
  -- Reading after writing

  -- Get after set: reading the written index returns the new value.
  get-set : ∀ {n} (xs : Vec A n) i y → (xs [ i ]≔ y) [ i ] ≡ y
  get-set (x ∷ xs) zero    y = refl
  get-set (x ∷ xs) (suc i) y = get-set xs i y

  -- Get after another set: every other index is untouched.
  get-set-other : ∀ {n} (xs : Vec A n) i j y → ¬ (i ≡ j) → (xs [ i ]≔ y) [ j ] ≡ xs [ j ]
  get-set-other (x ∷ xs) zero    zero    y ne = ⊥-elim (ne refl)
  get-set-other (x ∷ xs) zero    (suc j) y ne = refl
  get-set-other (x ∷ xs) (suc i) zero    y ne = refl
  get-set-other (x ∷ xs) (suc i) (suc j) y ne =
    get-set-other xs i j y (λ eq → ne (cong suc eq))

  -- Set after get: writing back what is there changes nothing.
  set-get : ∀ {n} (xs : Vec A n) i → xs [ i ]≔ (xs [ i ]) ≡ xs
  set-get (x ∷ xs) zero    = refl
  set-get (x ∷ xs) (suc i) = cong (x ∷_) (set-get xs i)

  -- Set after set: the second write wins.
  set-set : ∀ {n} (xs : Vec A n) i y z → (xs [ i ]≔ y) [ i ]≔ z ≡ xs [ i ]≔ z
  set-set (x ∷ xs) zero    y z = refl
  set-set (x ∷ xs) (suc i) y z = cong (x ∷_) (set-set xs i y z)

  -- Writes to different indices commute.
  set-comm : ∀ {n} (xs : Vec A n) i j y z → ¬ (i ≡ j) →
             (xs [ i ]≔ y) [ j ]≔ z ≡ (xs [ j ]≔ z) [ i ]≔ y
  set-comm xs i j y z ne = ext _ _ λ k → go k
    where
    go : ∀ k → ((xs [ i ]≔ y) [ j ]≔ z) [ k ] ≡ ((xs [ j ]≔ z) [ i ]≔ y) [ k ]
    go k with j ≟ k | i ≟ k
    ... | yes refl | yes refl = ⊥-elim (ne refl)
    ... | yes refl | no ni =
      trans (get-set (xs [ i ]≔ y) k z)
            (sym (trans (get-set-other (xs [ k ]≔ z) i k y ni) (get-set xs k z)))
    ... | no nj | yes refl =
      trans (get-set-other (xs [ k ]≔ y) j k z nj)
            (trans (get-set xs k y) (sym (get-set (xs [ j ]≔ z) k y)))
    ... | no nj | no ni =
      trans (get-set-other (xs [ i ]≔ y) j k z nj)
            (trans (get-set-other xs i k y ni)
                   (sym (trans (get-set-other (xs [ j ]≔ z) i k y ni)
                               (get-set-other xs j k z nj))))

  ----------------------------------------------------------------------
  -- Swapping two elements

  lookup-swap-j : ∀ {n} i j (xs : Vec A n) → swap i j xs [ j ] ≡ xs [ i ]
  lookup-swap-j i j xs = get-set (xs [ i ]≔ (xs [ j ])) j (xs [ i ])

  lookup-swap-i : ∀ {n} i j (xs : Vec A n) → swap i j xs [ i ] ≡ xs [ j ]
  lookup-swap-i i j xs with j ≟ i
  ... | yes refl = get-set (xs [ i ]≔ (xs [ i ])) i (xs [ i ])
  ... | no ne    = trans (get-set-other (xs [ i ]≔ (xs [ j ])) j i (xs [ i ]) ne)
                         (get-set xs i (xs [ j ]))

  lookup-swap-other : ∀ {n} i j k (xs : Vec A n) → ¬ (i ≡ k) → ¬ (j ≡ k) →
                      swap i j xs [ k ] ≡ xs [ k ]
  lookup-swap-other i j k xs ni nj =
    trans (get-set-other (xs [ i ]≔ (xs [ j ])) j k (xs [ i ]) nj)
          (get-set-other xs i k (xs [ j ]) ni)

  -- Swapping twice puts everything back.
  swap-involutive : ∀ {n} i j (xs : Vec A n) → swap i j (swap i j xs) ≡ xs
  swap-involutive i j xs = ext _ _ go
    where
    go : ∀ k → swap i j (swap i j xs) [ k ] ≡ xs [ k ]
    go k with j ≟ k
    ... | yes refl = trans (lookup-swap-j i k (swap i k xs)) (lookup-swap-i i k xs)
    ... | no nj with i ≟ k
    ...   | yes refl = trans (lookup-swap-i k j (swap k j xs)) (lookup-swap-j k j xs)
    ...   | no ni    = trans (lookup-swap-other i j k (swap i j xs) ni nj)
                             (lookup-swap-other i j k xs ni nj)

  -- The order of the two indices does not matter.
  swap-comm : ∀ {n} i j (xs : Vec A n) → swap i j xs ≡ swap j i xs
  swap-comm i j xs = ext _ _ go
    where
    go : ∀ k → swap i j xs [ k ] ≡ swap j i xs [ k ]
    go k with j ≟ k
    ... | yes refl = trans (lookup-swap-j i k xs) (sym (lookup-swap-i k i xs))
    ... | no nj with i ≟ k
    ...   | yes refl = trans (lookup-swap-i k j xs) (sym (lookup-swap-j j k xs))
    ...   | no ni    = trans (lookup-swap-other i j k xs ni nj)
                             (sym (lookup-swap-other j i k xs nj ni))

  ----------------------------------------------------------------------
  -- Building arrays

  lookup-replicate : ∀ {n} (x : A) (i : Fin n) → replicate n x [ i ] ≡ x
  lookup-replicate x zero    = refl
  lookup-replicate x (suc i) = lookup-replicate x i

  lookup-tabulate : ∀ {n} (f : Fin n → A) i → tabulate n f [ i ] ≡ f i
  lookup-tabulate f zero    = refl
  lookup-tabulate f (suc i) = lookup-tabulate (λ j → f (suc j)) i

  -- Every array is the tabulation of its own lookup.
  tabulate-lookup : ∀ {n} (xs : Vec A n) → tabulate n (xs [_]) ≡ xs
  tabulate-lookup xs = ext _ _ (lookup-tabulate (xs [_]))

  -- Inserting then removing at the same index gives the array back.
  lookup-insertAt : ∀ {n} (xs : Vec A n) i x → insertAt xs i x [ i ] ≡ x
  lookup-insertAt xs       zero    x = refl
  lookup-insertAt (y ∷ xs) (suc i) x = lookup-insertAt xs i x

  removeAt-insertAt : ∀ {n} (xs : Vec A n) i x → removeAt (insertAt xs i x) i ≡ xs
  removeAt-insertAt xs                zero    x = refl
  removeAt-insertAt {suc n} (y ∷ xs)  (suc i) x = cong (y ∷_) (removeAt-insertAt xs i x)

lookup-allFin : ∀ {n} (i : Fin n) → allFin n [ i ] ≡ i
lookup-allFin i = lookup-tabulate (λ j → j) i

------------------------------------------------------------------------
-- Pointwise operations

lookup-map : ∀ {A B : Set} {n} (f : A → B) (xs : Vec A n) i → map f xs [ i ] ≡ f (xs [ i ])
lookup-map f (x ∷ xs) zero    = refl
lookup-map f (x ∷ xs) (suc i) = lookup-map f xs i

lookup-zipWith : ∀ {A B C : Set} {n} (f : A → B → C) (xs : Vec A n) ys i →
                 zipWith f xs ys [ i ] ≡ f (xs [ i ]) (ys [ i ])
lookup-zipWith f (x ∷ xs) (y ∷ ys) zero    = refl
lookup-zipWith f (x ∷ xs) (y ∷ ys) (suc i) = lookup-zipWith f xs ys i

-- Mapping is tabulating the composite with lookup.
map-tabulate : ∀ {A B : Set} {n} (f : A → B) (xs : Vec A n) →
               map f xs ≡ tabulate n (λ i → f (xs [ i ]))
map-tabulate f xs = ext _ _ λ i → trans (lookup-map f xs i) (sym (lookup-tabulate _ i))

-- Mapping commutes with writing.
map-set : ∀ {A B : Set} {n} (f : A → B) (xs : Vec A n) i x →
          map f (xs [ i ]≔ x) ≡ map f xs [ i ]≔ f x
map-set f (y ∷ xs) zero    x = refl
map-set f (y ∷ xs) (suc i) x = cong (f y ∷_) (map-set f xs i x)

-- A pointwise operation that commutes in its arguments commutes on arrays.
zipWith-comm : ∀ {A B : Set} {n} (f : A → A → B) → (∀ x y → f x y ≡ f y x) →
               (xs ys : Vec A n) → zipWith f xs ys ≡ zipWith f ys xs
zipWith-comm f comm xs ys =
  ext _ _ λ i → trans (lookup-zipWith f xs ys i)
                      (trans (comm _ _) (sym (lookup-zipWith f ys xs i)))

------------------------------------------------------------------------
-- Examples

primes : Vec Nat 5
primes = 2 ∷ 3 ∷ 5 ∷ 7 ∷ 11 ∷ []

i2 i4 : Fin 5
i2 = suc (suc zero)
i4 = suc (suc (suc (suc zero)))

third : primes [ i2 ] ≡ 5
third = refl

swapped : swap i2 i4 primes ≡ 2 ∷ 3 ∷ 11 ∷ 7 ∷ 5 ∷ []
swapped = refl

doubled : map (λ n → n + n) primes [ i4 ] ≡ 22
doubled = refl

grown : insertAt primes (suc (suc zero)) 4 ≡ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 7 ∷ 11 ∷ []
grown = refl

indices : map (λ i → primes [ i ]) (allFin 5) ≡ primes
indices = refl
