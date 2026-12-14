{-# OPTIONS --safe --without-K #-}

module rules where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- A lane is a zero-based argument count within a head's row.
data Lane : Nat → Set where
  here : ∀ {n} → Lane (suc n)
  next : ∀ {n} → Lane n → Lane (suc n)

number : ∀ {n} → Lane n → Nat
number here = zero
number (next i) = suc (number i)

strip : ∀ {m n} → suc m ≡ suc n → m ≡ n
strip refl = refl

cancel : ∀ k {m n} → k + m ≡ k + n → m ≡ n
cancel zero p = p
cancel (suc k) p = cancel k (strip p)

data Empty : Set where

disjoint : ∀ {k} (i : Lane k) n → number i ≡ k + n → Empty
disjoint here n ()
disjoint (next i) n p = disjoint i n (strip p)

reverse : ∀ {x y : Nat} → x ≡ y → y ≡ x
reverse refl = refl

-- One page contains up to 64 rows. The address result holds for
-- arbitrary row counts and in particular for every row in that page.
address : Nat → Lane 8 → Nat
address zero i = number i
address (suc r) i = 8 + address r i

record Same {r s : Nat} {i j : Lane 8} : Set where
  constructor same
  field row : r ≡ s
        lane : number i ≡ number j

unique : ∀ r s i j → address r i ≡ address s j →
         Same {r} {s} {i} {j}
unique zero zero i j p = same refl p
unique zero (suc s) i j p with disjoint i (address s j) p
... | ()
unique (suc r) zero i j p with disjoint j (address r i) (reverse p)
... | ()
unique (suc r) (suc s) i j p with unique r s i j (cancel 8 p)
... | same refl q = same refl q

-- Repeating a declaration cannot replace the selected action.
insert : ∀ {A : Set} → A → Maybe A → Maybe A
insert x nothing = just x
insert x (just y) = just y

first-wins : ∀ {A} (x y : A) slot →
             insert y (insert x slot) ≡ insert x slot
first-wins x y nothing = refl
first-wins x y (just z) = refl
