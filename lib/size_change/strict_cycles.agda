{-# OPTIONS --safe --without-K #-}

module strict_cycles where

open import Agda.Builtin.Equality using (_≡_; refl)
open import order using (Order; le; lt; compose)

-- With one argument selected per function, a call either keeps the argument
-- of its callee equal to that of its caller or strictly decreases it.
data Step : Set where
  keeps drops : Step

order-of : Step → Order
order-of keeps = le
order-of drops = lt

-- A nonempty path of calls.
data Path : Set where
  last : Step → Path
  _then_ : Step → Path → Path

along : Path → Order
along (last step) = order-of step
along (step then path) = compose 0 (order-of step) (along path)

data Strict : Path → Set where
  only : Strict (last drops)
  here : ∀ {path} → Strict (drops then path)
  later : ∀ {step path} → Strict path → Strict (step then path)

data Either (A B : Set) : Set where
  inl : A → Either A B
  inr : B → Either A B

-- At cutoff zero the selected argument never becomes unknown along a path.
known : ∀ path → Either (along path ≡ le) (along path ≡ lt)
known (last keeps) = inl refl
known (last drops) = inr refl
known (keeps then path) with known path
... | inl same rewrite same = inl refl
... | inr less rewrite less = inr refl
known (drops then path) with known path
... | inl same rewrite same = inr refl
... | inr less rewrite less = inr refl

-- One strict step makes the whole path a usable strict decrease. The search
-- therefore only looks at the cycles made of weak calls.
strict-path : ∀ {path} → Strict path → along path ≡ lt
strict-path only = refl
strict-path (here {path}) with known path
... | inl same rewrite same = refl
... | inr less rewrite less = refl
strict-path (later {keeps} strict) rewrite strict-path strict = refl
strict-path (later {drops} strict) rewrite strict-path strict = refl
