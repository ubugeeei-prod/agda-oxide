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

-- After selecting one field of a complementary system, two proof slots
-- precede the endpoint. The body can use any function of its indicated
-- reads. Only the tail positions actually read must survive restriction.
module FaceSlots {Value : Set} (restrict : Value → Value) where
  all-slots : List Value → List Value
  all-slots [] = []
  all-slots (x ∷ xs) = restrict x ∷ all-slots xs

  lookup : List Value → ℕ → Maybe Value
  lookup [] _ = nothing
  lookup (x ∷ xs) zero = just x
  lookup (x ∷ xs) (suc i) = lookup xs i

  data Independent : List Value → ℕ → Set where
    here : ∀ {x xs} → restrict x ≡ x → Independent (x ∷ xs) zero
    later : ∀ {x xs i} → Independent xs i → Independent (x ∷ xs) (suc i)

  keep : ∀ {xs i} → Independent xs i → lookup (all-slots xs) i ≡ lookup xs i
  keep (here eq) rewrite eq = refl
  keep (later ok) = keep ok

  data Covered (xs : List Value) : ℕ → Set where
    branch : Covered xs zero
    outer : Covered xs (suc zero)
    point : Covered xs (suc (suc zero))
    tail : ∀ {i} → Independent xs i → Covered xs (suc (suc (suc i)))

  data Reads (xs : List Value) : List ℕ → Set where
    done : Reads xs []
    read : ∀ {i is} → Covered xs i → Reads xs is → Reads xs (i ∷ is)

  gather : List Value → List ℕ → List (Maybe Value)
  gather env [] = []
  gather env (i ∷ is) = lookup env i ∷ gather env is

  same : ∀ proof endpoint {xs is} → Reads xs is →
         gather (proof ∷ proof ∷ endpoint ∷ all-slots xs) is ≡
         gather (proof ∷ proof ∷ endpoint ∷ xs) is
  same p e done = refl
  same p e (read branch rest) rewrite same p e rest = refl
  same p e (read outer rest) rewrite same p e rest = refl
  same p e (read point rest) rewrite same p e rest = refl
  same p e (read (tail ok) rest) rewrite keep ok | same p e rest = refl

  selected : ∀ (body : List (Maybe Value) → Value) proof endpoint {xs is} → Reads xs is →
             body (gather (proof ∷ proof ∷ endpoint ∷ all-slots xs) is) ≡
             body (gather (proof ∷ proof ∷ endpoint ∷ xs) is)
  selected body p e ok rewrite same p e ok = refl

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
