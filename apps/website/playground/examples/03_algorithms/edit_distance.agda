module edit_distance where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The Levenshtein distance: the least number of insertions, deletions and
-- substitutions of single characters that turn one string into another.
-- It is defined by its recurrence on the two strings, and computed by the
-- Wagner–Fischer table, one row per character of the first string. The
-- table is proved to hold the recurrence's value for every pair of
-- suffixes. The distance is proved to be zero exactly on equal strings
-- and to be symmetric. The triangle inequality, which would make it a
-- metric, is not proved here; neither is the claim that the recurrence
-- counts the shortest edit script.

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

infix 3 ¬_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Naturals

min : Nat → Nat → Nat
min zero    n       = zero
min (suc m) zero    = zero
min (suc m) (suc n) = suc (min m n)

min-comm : ∀ m n → min m n ≡ min n m
min-comm zero    zero    = refl
min-comm zero    (suc n) = refl
min-comm (suc m) zero    = refl
min-comm (suc m) (suc n) = cong suc (min-comm m n)

min-assoc : ∀ a b c → min (min a b) c ≡ min a (min b c)
min-assoc zero    b       c       = refl
min-assoc (suc a) zero    c       = refl
min-assoc (suc a) (suc b) zero    = refl
min-assoc (suc a) (suc b) (suc c) = cong suc (min-assoc a b c)

min3 : Nat → Nat → Nat → Nat
min3 a b c = min a (min b c)

min3-swap : ∀ a b c → min3 a b c ≡ min3 b a c
min3-swap a b c =
  trans (sym (min-assoc a b c)) (trans (cong (λ z → min z c) (min-comm a b)) (min-assoc b a c))

min3-zero : ∀ a b → min3 a b 0 ≡ 0
min3-zero zero    zero    = refl
min3-zero zero    (suc b) = refl
min3-zero (suc a) zero    = refl
min3-zero (suc a) (suc b) = refl

-- Only the third argument can make the minimum of two successors zero.
min3-suc-zero : ∀ a b c → min3 (suc a) (suc b) c ≡ 0 → c ≡ 0
min3-suc-zero a b zero    _ = refl
min3-suc-zero a b (suc c) ()

+-zero : ∀ m n → m + n ≡ 0 → m ≡ 0
+-zero zero    n _ = refl
+-zero (suc m) n ()

+-zero-r : ∀ m n → m + n ≡ 0 → n ≡ 0
+-zero-r zero    n e = e
+-zero-r (suc m) n ()

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

==-sym : ∀ m n → (m == n) ≡ (n == m)
==-sym zero    zero    = refl
==-sym zero    (suc n) = refl
==-sym (suc m) zero    = refl
==-sym (suc m) (suc n) = ==-sym m n

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    _ = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

------------------------------------------------------------------------
-- The distance

length : List Char → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- A substitution costs 1 unless the characters are equal.
bit : Bool → Nat
bit true  = 0
bit false = 1

cost : Char → Char → Nat
cost x y = bit (primCharToNat x == primCharToNat y)

-- Delete x, insert y, or substitute y for x.
lev : List Char → List Char → Nat
lev []       ys       = length ys
lev (x ∷ xs) []       = suc (length xs)
lev (x ∷ xs) (y ∷ ys) = min3 (suc (lev xs (y ∷ ys))) (suc (lev (x ∷ xs) ys)) (lev xs ys + cost x y)

------------------------------------------------------------------------
-- The Wagner–Fischer table

-- The suffixes of ys, longest first.
sufs : List Char → List (List Char)
sufs []       = [] ∷ []
sufs (y ∷ ys) = (y ∷ ys) ∷ sufs ys

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

hd : List Nat → Nat
hd []      = 0
hd (n ∷ _) = n

tl : List Nat → List Nat
tl []       = []
tl (_ ∷ ns) = ns

-- The row of the empty string: the lengths of the suffixes.
lengths : List Char → List Nat
lengths []       = 0 ∷ []
lengths (y ∷ ys) = suc (length ys) ∷ lengths ys

-- The next row, for x ∷ xs, from the row of xs. Each cell reads the cell
-- above it, the cell above and to the right, and the new cell to its
-- right, which is computed first.
cons3 : Nat → Nat → Nat → List Nat → List Nat
cons3 above diagonal k right = min3 (suc above) (suc (hd right)) (diagonal + k) ∷ right

step : Char → List Char → List Nat → List Nat
step x []       above = suc (hd above) ∷ []
step x (y ∷ ys) above = cons3 (hd above) (hd (tl above)) (cost x y) (step x ys (tl above))

table : List Char → List Char → List Nat
table []       ys = lengths ys
table (x ∷ xs) ys = step x ys (table xs ys)

distance : List Char → List Char → Nat
distance xs ys = hd (table xs ys)

lev-nil : ∀ xs → lev xs [] ≡ length xs
lev-nil []       = refl
lev-nil (x ∷ xs) = refl

hd-sufs : ∀ (f : List Char → Nat) ys → hd (map f (sufs ys)) ≡ f ys
hd-sufs f []       = refl
hd-sufs f (y ∷ ys) = refl

lengths-correct : ∀ ys → lengths ys ≡ map (lev []) (sufs ys)
lengths-correct []       = refl
lengths-correct (y ∷ ys) = cong (suc (length ys) ∷_) (lengths-correct ys)

step-correct : ∀ x xs ys → step x ys (map (lev xs) (sufs ys)) ≡ map (lev (x ∷ xs)) (sufs ys)
step-correct x xs []       = cong (λ n → suc n ∷ []) (lev-nil xs)
step-correct x xs (y ∷ ys) =
  trans (cong (cons3 (lev xs (y ∷ ys)) (hd (map (lev xs) (sufs ys))) (cost x y)) (step-correct x xs ys))
        (cong₂ (λ a b → min3 (suc (lev xs (y ∷ ys))) (suc a) (b + cost x y) ∷ map (lev (x ∷ xs)) (sufs ys))
               (hd-sufs (lev (x ∷ xs)) ys) (hd-sufs (lev xs) ys))

-- Row xs of the table holds the distance from xs to every suffix of ys.
table-correct : ∀ xs ys → table xs ys ≡ map (lev xs) (sufs ys)
table-correct []       ys = lengths-correct ys
table-correct (x ∷ xs) ys = trans (cong (step x ys) (table-correct xs ys)) (step-correct x xs ys)

distance-correct : ∀ xs ys → distance xs ys ≡ lev xs ys
distance-correct xs ys = trans (cong hd (table-correct xs ys)) (hd-sufs (lev xs) ys)

------------------------------------------------------------------------
-- Properties of the distance

cost-refl : ∀ x → cost x x ≡ 0
cost-refl x rewrite ==-refl (primCharToNat x) = refl

cost-sym : ∀ x y → cost x y ≡ cost y x
cost-sym x y = cong bit (==-sym (primCharToNat x) (primCharToNat y))

cost-zero : ∀ x y → cost x y ≡ 0 → x ≡ y
cost-zero x y e with primCharToNat x == primCharToNat y in eq
... | true  = primCharToNatInjective x y (==-sound _ _ eq)
cost-zero x y () | false

-- A string is at distance zero from itself.
lev-refl : ∀ xs → lev xs xs ≡ 0
lev-refl []       = refl
lev-refl (x ∷ xs) =
  trans (cong (min3 (suc (lev xs (x ∷ xs))) (suc (lev (x ∷ xs) xs)))
              (cong₂ _+_ (lev-refl xs) (cost-refl x)))
        (min3-zero (suc (lev xs (x ∷ xs))) (suc (lev (x ∷ xs) xs)))

-- Only equal strings are at distance zero.
lev-zero : ∀ xs ys → lev xs ys ≡ 0 → xs ≡ ys
lev-zero []       []       _ = refl
lev-zero []       (y ∷ ys) ()
lev-zero (x ∷ xs) []       ()
lev-zero (x ∷ xs) (y ∷ ys) e with min3-suc-zero (lev xs (y ∷ ys)) (lev (x ∷ xs) ys) _ e
... | d = cong₂ _∷_ (cost-zero x y (+-zero-r (lev xs ys) (cost x y) d))
                    (lev-zero xs ys (+-zero (lev xs ys) (cost x y) d))

-- Editing is reversible: the distance is symmetric.
lev-sym : ∀ xs ys → lev xs ys ≡ lev ys xs
lev-sym []       []       = refl
lev-sym []       (y ∷ ys) = refl
lev-sym (x ∷ xs) []       = refl
lev-sym (x ∷ xs) (y ∷ ys) =
  trans (cong₂ (λ p q → min3 (suc p) (suc q) (lev xs ys + cost x y))
               (lev-sym xs (y ∷ ys)) (lev-sym (x ∷ xs) ys))
  (trans (cong (min3 (suc (lev (y ∷ ys) xs)) (suc (lev ys (x ∷ xs))))
               (cong₂ _+_ (lev-sym xs ys) (cost-sym x y)))
         (min3-swap (suc (lev (y ∷ ys) xs)) (suc (lev ys (x ∷ xs))) (lev ys xs + cost y x)))

-- The same facts for the table.
distance-refl : ∀ xs → distance xs xs ≡ 0
distance-refl xs = trans (distance-correct xs xs) (lev-refl xs)

distance-sym : ∀ xs ys → distance xs ys ≡ distance ys xs
distance-sym xs ys =
  trans (distance-correct xs ys) (trans (lev-sym xs ys) (sym (distance-correct ys xs)))

------------------------------------------------------------------------
-- Examples

chars : String → List Char
chars = primStringToList

-- kitten → sitten → sittin → sitting.
kitten : distance (chars "kitten") (chars "sitting") ≡ 3
kitten = refl

flaw : distance (chars "flaw") (chars "lawn") ≡ 2
flaw = refl

-- The row of "ab" against the suffixes "abc", "bc", "c" and "".
row : table (chars "ab") (chars "abc") ≡ 1 ∷ 2 ∷ 2 ∷ 2 ∷ []
row = refl
