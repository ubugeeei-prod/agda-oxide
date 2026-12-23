{-# OPTIONS --safe --without-K #-}

module index_dependencies where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- What a variable depends on: itself, or what its type mentions, in turn.
module Reach (Variable : Set) (Mentions : Variable → Variable → Set) where

  data _∈_ (x : Variable) : List Variable → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  data Depends : Variable → Variable → Set where
    itself : ∀ {x} → Depends x x
    through : ∀ {x y z} → Mentions x y → Depends y z → Depends x z

  data Any (P : Variable → Set) : List Variable → Set where
    first : ∀ {x xs} → P x → Any P (x ∷ xs)
    later : ∀ {x xs} → Any P xs → Any P (x ∷ xs)

  -- A walk replaces a pending variable by what its type mentions.
  data _++_≡≡_ : List Variable → List Variable → List Variable → Set where
    done : ∀ {ys} → [] ++ ys ≡≡ ys
    step : ∀ {x xs ys zs} → xs ++ ys ≡≡ zs → (x ∷ xs) ++ ys ≡≡ (x ∷ zs)

  data Walk (target : Variable) : List Variable → Set where
    found : ∀ {xs} → Walk target (target ∷ xs)
    visit : ∀ {x xs mentioned pending} →
            (∀ {y} → y ∈ mentioned → Mentions x y) →
            mentioned ++ xs ≡≡ pending →
            Walk target pending → Walk target (x ∷ xs)

  split : ∀ {P xs ys zs} → xs ++ ys ≡≡ zs → Any P zs →
          (A : Set) → (Any P xs → A) → (Any P ys → A) → A
  split done any A left right = right any
  split (step rest) (first p) A left right = left (first p)
  split (step rest) (later any) A left right =
    split rest any A (λ found → left (later found)) right

  mentioned-depends : ∀ {x z ys} → (∀ {y} → y ∈ ys → Mentions x y) →
                      Any (λ y → Depends y z) ys → Depends x z
  mentioned-depends mentions (first d) = through (mentions here) d
  mentioned-depends mentions (later any) =
    mentioned-depends (λ p → mentions (there p)) any

  -- A walk that finds the target proves that a start depends on it.
  sound : ∀ {target pending} → Walk target pending →
          Any (λ x → Depends x target) pending
  sound found = first itself
  sound {target} (visit mentions joined walk) =
    split joined (sound walk) (Any (λ x → Depends x target) _)
      (λ any → first (mentioned-depends mentions any)) later
