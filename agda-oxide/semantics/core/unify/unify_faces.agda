{-# OPTIONS --safe --without-K #-}

module unify_faces where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- A sealed line can only be observed through its declared endpoints
-- and its action at a point. The prefix equality is an input here.
module SealedLine {A I B : Set} (i0 i1 : I) (line : A → I → B) where
  record Observation (a : A) (left right : B) (body : I → B) : Set where
    field
      start : line a i0 ≡ left
      end : line a i1 ≡ right
      point : (i : I) → line a i ≡ body i

  align : ∀ {a b left right} → a ≡ b →
          line b i0 ≡ left → line b i1 ≡ right →
          Observation a left right (λ i → line b i)
  align refl first last = record
    { start = first
    ; end = last
    ; point = λ i → refl
    }

-- During an interval of stable solutions the same open readback can be
-- evaluated at every face. Each map still supplies its own endpoints.
-- The runtime must establish stability again after a successful solve.
module FaceReadback {Term Map Result : Set} (at : Map → Term → Result) where
  fresh : List (Σ Map (λ _ → Term)) → List Result
  fresh [] = []
  fresh ((m , t) ∷ rest) = at m t ∷ fresh rest

  shared : Term → List (Σ Map (λ _ → Term)) → List Result
  shared t [] = []
  shared t ((m , _) ∷ rest) = at m t ∷ shared t rest

  data Stable (t : Term) : List (Σ Map (λ _ → Term)) → Set where
    done : Stable t []
    step : ∀ {m u rest} → t ≡ u → Stable t rest → Stable t ((m , u) ∷ rest)

  preserves : ∀ {t xs} → Stable t xs → shared t xs ≡ fresh xs
  preserves done = refl
  preserves (step refl rest) rewrite preserves rest = refl

-- One original Glue argument, fixed globals and a fixed level. Assume
-- equal solve and retraction counts give the same completed open term
-- within this comparison. The map is an input to evaluation only.
module GlueReadback {Term Map Result : Set}
                    (read : ℕ → ℕ → Term) (at : Map → Term → Result) where
  same : ℕ → ℕ → Bool
  same zero zero = true
  same (suc x) (suc y) = same x y
  same _ _ = false

  sound : ∀ x y → same x y ≡ true → x ≡ y
  sound zero zero p = refl
  sound zero (suc _) ()
  sound (suc _) zero ()
  sound (suc x) (suc y) p rewrite sound x y p = refl

  -- The earlier map never supplies the environment to the next use.
  image : ℕ → ℕ → ℕ → ℕ → Map → Result
  image s r s′ r′ m with same s s′ | same r r′
  ... | true | true = at m (read s r)
  ... | _ | _ = at m (read s′ r′)

  preserves : ∀ s r s′ r′ m → image s r s′ r′ m ≡ at m (read s′ r′)
  preserves s r s′ r′ m with same s s′ in p | same r r′ in q
  ... | true | true rewrite sound s s′ p | sound r r′ q = refl
  ... | true | false = refl
  ... | false | _ = refl

-- The middle family of composition is independent of its proof input.
-- Both irrelevant goals still obtain witnesses after that input drops.
module NarrowedEvidence where
  f : ℕ → .Bool → ℕ
  f zero _ = zero
  f (suc n) p = suc (f n p)

  back : ∀ n .(p : Bool) → f n p ≡ n
  back zero _ = refl
  back (suc n) p rewrite back n p = refl

  compose : {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
            (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → (x : A) → C (g x)
  compose f g x = f (g x)

  injective : .(p q : Bool) → (n m : ℕ) → f n p ≡ f m q → n ≡ m
  injective p q n m rewrite back n p | back m q = λ eq → eq

  identity : (i j : ℕ) → i ≡ j → i ≡ j
  identity i j eq = eq

  test : (n m : ℕ) → f n true ≡ f m false → n ≡ m
  test n m = compose (injective _ _ n m) (identity _ _)

  computes : test 0 0 refl ≡ refl
  computes = refl
