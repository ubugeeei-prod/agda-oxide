module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Backtracking search for subset sum: choose some elements of a list that
-- add up to a target. Each element is first tried in the solution; if no
-- solution follows, the search backtracks and leaves it out. The search is
-- proved sound and complete.

data ⊥ : Set where

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sum : List Nat → Nat
sum []       = 0
sum (x ∷ xs) = x + sum xs

-- ys ⊆ xs: ys keeps some elements of xs, in order.
data _⊆_ : List Nat → List Nat → Set where
  []   : [] ⊆ []
  keep : ∀ {x xs ys} → ys ⊆ xs → (x ∷ ys) ⊆ (x ∷ xs)
  drop : ∀ {x xs ys} → ys ⊆ xs → ys ⊆ (x ∷ xs)

-- Does x fit into the target t, and what remains if it does?
data Fits (x t : Nat) : Set where
  fits : (r : Nat) → x + r ≡ t → Fits x t
  over : (∀ r → x + r ≡ t → ⊥) → Fits x t

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

fit : ∀ x t → Fits x t
fit zero    t       = fits t refl
fit (suc x) zero    = over (λ r ())
fit (suc x) (suc t) with fit x t
... | fits r p = fits r (cong suc p)
... | over q   = over (λ r p → q r (suc-injective p))

-- The search: try x, and backtrack to the rest when that fails.
search : List Nat → Nat → Maybe (List Nat)
search []       zero    = just []
search []       (suc t) = nothing
search (x ∷ xs) t with fit x t
... | over _   = search xs t
... | fits r _ with search xs r
...   | just ys = just (x ∷ ys)
...   | nothing = search xs t

-- P holds of the answer, if there is one.
Answer : (List Nat → Set) → Maybe (List Nat) → Set
Answer P (just ys) = P ys
Answer P nothing   = ⊤

Solves : List Nat → Nat → List Nat → Set
Solves xs t ys = (ys ⊆ xs) × (sum ys ≡ t)

-- Soundness: every returned list is a sublist with the target sum.
skip : ∀ {x xs t} m → Answer (Solves xs t) m → Answer (Solves (x ∷ xs) t) m
skip (just ys) (p , e) = drop p , e
skip nothing   _       = tt

sound : ∀ xs t → Answer (Solves xs t) (search xs t)
sound []       zero    = [] , refl
sound []       (suc t) = tt
sound (x ∷ xs) t with fit x t
... | over _   = skip (search xs t) (sound xs t)
... | fits r e with search xs r | sound xs r
...   | just ys | (p , s) = keep p , trans (cong (x +_) s) e
...   | nothing | _       = skip (search xs t) (sound xs t)

-- Completeness: if some sublist reaches the target, the search succeeds.
IsJust : Maybe (List Nat) → Set
IsJust (just _) = ⊤
IsJust nothing  = ⊥

+-cancelˡ : ∀ x {a b} → x + a ≡ x + b → a ≡ b
+-cancelˡ zero    e = e
+-cancelˡ (suc x) e = +-cancelˡ x (suc-injective e)

complete : ∀ {xs ys} t → ys ⊆ xs → sum ys ≡ t → IsJust (search xs t)
complete zero    []       e = tt
complete (suc t) []       ()
complete {x ∷ xs} t (drop p) e with fit x t
... | over _   = complete t p e
... | fits r _ with search xs r
...   | just _  = tt
...   | nothing = complete t p e
complete {x ∷ xs} {x ∷ ys} t (keep p) e with fit x t
... | over q   with q (sum ys) e
...   | ()
complete {x ∷ xs} {x ∷ ys} t (keep p) e | fits r f
  with search xs r | complete r p (+-cancelˡ x (trans e (sym f)))
...   | just _  | _  = tt
...   | nothing | ()

example : search (8 ∷ 6 ∷ 7 ∷ 5 ∷ 3 ∷ []) 16 ≡ just (8 ∷ 5 ∷ 3 ∷ [])
example = refl
