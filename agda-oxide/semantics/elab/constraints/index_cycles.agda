{-# OPTIONS --safe --without-K #-}

module index_cycles where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

data ⊥ : Set where

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Without path constructors a term is not a proper part of itself.
module Cycles where

  data Tree : Set where
    leaf : Tree
    node : Tree → Tree → Tree

  data _≤_ : Nat → Nat → Set where
    done : ∀ {n} → n ≤ n
    step : ∀ {m n} → m ≤ n → m ≤ suc n

  lower : ∀ {m n} → suc m ≤ n → m ≤ n
  lower done = step done
  lower (step p) = step (lower p)

  peel : ∀ {m n} → suc m ≤ suc n → m ≤ n
  peel done = done
  peel (step p) = lower p

  irreflexive : ∀ n → suc n ≤ n → ⊥
  irreflexive (suc n) p = irreflexive n (peel p)

  size : Tree → Nat
  size leaf = zero
  size (node s t) = suc (size s + size t)

  left : ∀ m n → m ≤ (m + n)
  left zero zero = done
  left zero (suc n) = step (left zero n)
  left (suc m) n = raise (left m n)
    where
    raise : ∀ {a b} → a ≤ b → suc a ≤ suc b
    raise done = done
    raise (step p) = step (raise p)

  right : ∀ m n → n ≤ (m + n)
  right zero n = done
  right (suc m) n = step (right m n)

  trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  trans p done = p
  trans p (step q) = step (trans p q)

  -- [x ⊏ t]: the variable is reached through constructors only.
  data _⊏_ (x : Tree) : Tree → Set where
    here₁ : ∀ {t} → x ⊏ node x t
    here₂ : ∀ {s} → x ⊏ node s x
    down₁ : ∀ {s t} → x ⊏ s → x ⊏ node s t
    down₂ : ∀ {s t} → x ⊏ t → x ⊏ node s t

  raise : ∀ {a b} → a ≤ b → suc a ≤ suc b
  raise done = done
  raise (step p) = step (raise p)

  smaller : ∀ {x t} → x ⊏ t → suc (size x) ≤ size t
  smaller {x} (here₁ {t}) = raise (left (size x) (size t))
  smaller {x} (here₂ {s}) = raise (right (size s) (size x))
  smaller (down₁ {s} {t} p) =
    trans (smaller p) (step (left (size s) (size t)))
  smaller (down₂ {s} {t} p) =
    trans (smaller p) (step (right (size s) (size t)))

  no-cycle : ∀ {x t} → x ⊏ t → x ≡ t → ⊥
  no-cycle {x} p refl = irreflexive (size x) (smaller p)

-- One identification below an ordinary constructor is enough for the cyclic
-- equation to have a solution. The rule cannot look only at the outermost
-- constructor.
module Quotient
  (A B : Set)
  (wrap : B → A)
  (point : B)
  (embed : A → B)
  (path : ∀ a → embed (wrap (embed a)) ≡ embed a)
  where

  solution : A
  solution = wrap (embed (wrap point))

  cyclic : solution ≡ wrap (embed solution)
  cyclic = cong wrap (sym (path (wrap point)))
    where
    sym : {x y : B} → x ≡ y → y ≡ x
    sym refl = refl
