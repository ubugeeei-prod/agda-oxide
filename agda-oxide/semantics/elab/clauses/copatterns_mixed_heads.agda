{-# OPTIONS --safe --without-K #-}

module copatterns_mixed_heads where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Splitting the tree first exposes a pair in the result. Each second
-- field takes a further argument and the fork clause recurses.
module ComputedFamily where
  data Tree : Set where
    tip : ℕ → Tree
    fork : Tree → Tree

  P : Tree → Set
  P (tip n) = Σ ℕ (λ _ → ℕ → ℕ)
  P (fork t) = Σ ℕ (λ _ → ℕ → P t)

  raise : (t : Tree) → P t → P t
  raise (tip n) (k , h) .fst = k
  raise (tip n) (_ , h) .snd m = h m
  raise (fork t) (k , h) .fst = k
  raise (fork t) (_ , h) .snd m = raise t (h m)

  first : ∀ t k h → fst (raise (fork t) (k , h)) ≡ k
  first t k h = refl

  step : ∀ t k h m → snd (raise (fork t) (k , h)) m ≡ raise t (h m)
  step t k h m = refl

  leaf : ∀ n k h m → snd (raise (tip n) (k , h)) m ≡ h m
  leaf n k h m = refl

module OperatorPattern where
  data Choice : Set where
    [_] : ℕ → Choice
    none : Choice

  pair : ℕ → Choice → Σ ℕ (λ _ → ℕ)
  fst (pair n [ x ]) = x
  snd (pair n [ x ]) = n
  pair n none = n , n

  point : ∀ n x → pair n [ x ] ≡ (x , n)
  point n x = refl

  other : ∀ n → pair n none ≡ (n , n)
  other n = refl

-- Splitting the clauses. A clause is represented by the field it defines,
-- one of two here; the clauses of a field are those that carry it, in order.

same : Bool → Bool → Bool
same true true = true
same false false = true
same true false = false
same false true = false

part : Bool → List Bool → List Bool
part f [] = []
part f (c ∷ cs) with same f c
... | true = c ∷ part f cs
... | false = part f cs

length : List Bool → ℕ
length [] = 0
length (c ∷ cs) = suc (length cs)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

-- Every clause goes to exactly one field: none is dropped, none is used twice.
partition : ∀ cs → length (part false cs) + length (part true cs) ≡ length cs
partition [] = refl
partition (true ∷ cs)
  rewrite +-suc (length (part false cs)) (length (part true cs))
        | partition cs = refl
partition (false ∷ cs) rewrite partition cs = refl

-- A part holds only clauses of its own field.
data All (f : Bool) : List Bool → Set where
  [] : All f []
  _∷_ : ∀ {cs} → same f f ≡ true → All f cs → All f (f ∷ cs)

same-refl : ∀ f → same f f ≡ true
same-refl true = refl
same-refl false = refl

part-own : ∀ f cs → All f (part f cs)
part-own f [] = []
part-own true (true ∷ cs) = refl ∷ part-own true cs
part-own true (false ∷ cs) = part-own true cs
part-own false (true ∷ cs) = part-own false cs
part-own false (false ∷ cs) = refl ∷ part-own false cs

-- The prefix hole contains the whole constructor application. Both
-- projections refer to the same predecessor, including under the record.
module AppliedArgument where
  record Box (n : ℕ) : Set where
    constructor box
    field next : ℕ
          step : next ≡ suc n
  open Box using (next; step)

  pack_ : ℕ → Σ ℕ Box
  pack zero = zero , box (suc zero) refl
  fst (pack suc n) = n
  next (snd (pack suc n)) = suc n
  step (snd (pack suc n)) = refl

  first : ∀ n → fst (pack suc n) ≡ n
  first n = refl

  second : ∀ n → next (snd (pack suc n)) ≡ suc n
  second n = refl

-- The last projection omits both names. Its predecessor remains
-- independent of the two implicit arguments supplied to the branch.
module NamedProjections where
  Pair : Set
  Pair = Σ ℕ (λ _ → ℕ)

  test : {A B : ℕ} → ℕ → Σ ℕ (λ _ → ℕ → Pair)
  fst (test {A = a} {B = b} zero) = a
  snd (test {A = a} {B = b} zero) m = b , m
  fst (test {A = a} {B = b} (suc n)) = a
  fst (snd (test {A = a} {B = b} (suc n)) m) = b
  snd (snd (test (suc n)) m) = n

  retained : ∀ a b n m → fst (snd (test {a} {b} (suc n)) m) ≡ b
  retained a b n m = refl

  independent : ∀ a b n m → snd (snd (test {a} {b} (suc n)) m) ≡ n
  independent a b n m = refl
