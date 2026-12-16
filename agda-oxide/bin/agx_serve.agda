{-# OPTIONS --safe --without-K #-}

module agx_serve where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- The threads of `ag2o lsp` meet in bounded channels. A page's message is
-- offered: a full channel refuses it and stays as it was, so a page can
-- never grow the session's queue. Items leave in the order they came.

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

length : ∀ {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

snoc : ∀ {A : Set} → List A → A → List A
snoc [] y = y ∷ []
snoc (x ∷ xs) y = x ∷ snoc xs y

-- A channel with its limit; items are oldest first.
record Channel (A : Set) : Set where
  constructor channel
  field
    limit : Nat
    items : List A

open Channel using (limit; items)

offer : ∀ {A : Set} → Channel A → A → Bool × Channel A
offer (channel n xs) x with length xs < n
... | true = true , channel n (snoc xs x)
... | false = false , channel n xs

receive : ∀ {A : Set} → Channel A → Maybe (A × Channel A)
receive (channel n []) = nothing
receive (channel n (x ∷ xs)) = just (x , channel n xs)

-- A refused offer leaves the channel unchanged.
refused-unchanged : ∀ {A : Set} (c : Channel A) x →
  fst (offer c x) ≡ false → snd (offer c x) ≡ c
refused-unchanged (channel n xs) x refusal with length xs < n
refused-unchanged (channel n xs) x () | true
... | false = refl

-- An accepted offer adds exactly one item, at the end.
accepted-appends : ∀ {A : Set} (c : Channel A) x →
  fst (offer c x) ≡ true → items (snd (offer c x)) ≡ snoc (items c) x
accepted-appends (channel n xs) x acceptance with length xs < n
... | true = refl
accepted-appends (channel n xs) x () | false

-- The oldest item leaves first, even after a newer one arrives.
first-in-first-out : ∀ {A : Set} n (x y : A) xs →
  receive (channel n (snoc (x ∷ xs) y)) ≡ just (x , channel n (snoc xs y))
first-in-first-out n x y xs = refl
