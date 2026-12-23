{-# OPTIONS --safe --without-K #-}

module corpus_collect where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module Batches {A : Set} where
  -- The next batch of at most this many files, and the files after it.
  take : Nat → List A → Σ (List A) (λ _ → List A)
  take zero files = [] , files
  take (suc n) [] = [] , []
  take (suc n) (file ∷ files) with take n files
  ... | batch , rest = file ∷ batch , rest

  -- One step checks a batch and goes on with the rest. The loop ends when no
  -- file is left; the bound on the steps only makes the recursion structural.
  emitted : (steps jobs : Nat) → List A → List A
  emitted steps jobs [] = []
  emitted zero jobs (file ∷ files) = []
  emitted (suc steps) jobs (file ∷ files) =
    fst (take jobs (file ∷ files)) ++
    emitted steps jobs (snd (take jobs (file ∷ files)))

  take-all : ∀ n files → fst (take n files) ++ snd (take n files) ≡ files
  take-all zero files = refl
  take-all (suc n) [] = refl
  take-all (suc n) (file ∷ files) rewrite take-all n files = refl

  -- At most this many files.
  data Within : Nat → List A → Set where
    none : ∀ {n} → Within n []
    one-more : ∀ {n file files} → Within n files → Within (suc n) (file ∷ files)

  weaken : ∀ {n files} → Within n files → Within (suc n) files
  weaken none = none
  weaken (one-more w) = one-more (weaken w)

  rest-within : ∀ n {bound files} → Within bound files →
    Within bound (snd (take n files))
  rest-within zero w = w
  rest-within (suc n) none = none
  rest-within (suc n) (one-more w) = weaken (rest-within n w)

  -- With at least one job, as many steps as files suffice, and every file has
  -- its row, once, in file order.
  emitted-in-order : ∀ steps jobs {files} → Within steps files →
    emitted steps (suc jobs) files ≡ files
  emitted-in-order steps jobs none = refl
  emitted-in-order (suc steps) jobs (one-more {files = files} w)
    rewrite emitted-in-order steps jobs (rest-within jobs w)
          | take-all jobs files = refl

-- Threads, child processes and written files are covered by executable cases.
