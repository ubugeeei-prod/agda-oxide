{-# OPTIONS --safe --without-K #-}

-- What a value reaches before evaluation covers what its normal form mentions.
module value_graph where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

data Either (A B : Set) : Set where
  left : A → Either A B
  right : B → Either A B

-- The body of a definition has one [parameter]. The same constructors build
-- the arguments and captures of a value.
data Term (Name : Set) : Set where
  parameter : Term Name
  name : Name → Term Name
  apply : Term Name → Term Name → Term Name

module Walk
  {Name : Set}
  (body : Name → Term Name)
  -- Whether the walk reads the body of a definition.
  (opened : Name → Bool)
  -- What the walk looks for.
  (sought : Name)
  where

  fill : Term Name → Term Name → Term Name
  fill parameter argument = argument
  fill (name f) _ = name f
  fill (apply f x) argument = apply (fill f argument) (fill x argument)

  -- Evaluation unfolds a call in any position and in any order.
  data _⟶_ : Term Name → Term Name → Set where
    unfold : ∀ f argument → apply (name f) argument ⟶ fill (body f) argument
    in-function : ∀ {f g x} → f ⟶ g → apply f x ⟶ apply g x
    in-argument : ∀ {f x y} → x ⟶ y → apply f x ⟶ apply f y

  data _⟶*_ : Term Name → Term Name → Set where
    done : ∀ {t} → t ⟶* t
    step : ∀ {t u v} → t ⟶ u → u ⟶* v → t ⟶* v

  data Mentions : Term Name → Set where
    here : Mentions (name sought)
    in-function : ∀ {f x} → Mentions f → Mentions (apply f x)
    in-argument : ∀ {f x} → Mentions x → Mentions (apply f x)

  -- The graph behind a term includes the bodies of its definitions.
  data Reaches : Term Name → Set where
    here : Reaches (name sought)
    in-body : ∀ {f} → Reaches (body f) → Reaches (name f)
    in-function : ∀ {f x} → Reaches f → Reaches (apply f x)
    in-argument : ∀ {f x} → Reaches x → Reaches (apply f x)

  -- The walk reads arguments that a body discards, but only [opened] bodies.
  data Found : Term Name → Set where
    here : Found (name sought)
    in-body : ∀ {f} → opened f ≡ true → Found (body f) → Found (name f)
    in-function : ∀ {f x} → Found f → Found (apply f x)
    in-argument : ∀ {f x} → Found x → Found (apply f x)

  mentioned-reached : ∀ {t} → Mentions t → Reaches t
  mentioned-reached here = here
  mentioned-reached (in-function m) = in-function (mentioned-reached m)
  mentioned-reached (in-argument m) = in-argument (mentioned-reached m)

  -- Filling a body adds nothing to the body and the argument.
  fill-reached : ∀ t argument → Reaches (fill t argument) →
                 Either (Reaches t) (Reaches argument)
  fill-reached parameter _ r = right r
  fill-reached (name _) _ r = left r
  fill-reached (apply f x) argument (in-function r)
    with fill-reached f argument r
  ... | left r′ = left (in-function r′)
  ... | right r′ = right r′
  fill-reached (apply f x) argument (in-argument r)
    with fill-reached x argument r
  ... | left r′ = left (in-argument r′)
  ... | right r′ = right r′

  -- Evaluation reaches nothing new.
  step-reached : ∀ {t u} → t ⟶ u → Reaches u → Reaches t
  step-reached (unfold f argument) r with fill-reached (body f) argument r
  ... | left r′ = in-function (in-body r′)
  ... | right r′ = in-argument r′
  step-reached (in-function s) (in-function r) = in-function (step-reached s r)
  step-reached (in-function _) (in-argument r) = in-argument r
  step-reached (in-argument _) (in-function r) = in-function r
  step-reached (in-argument s) (in-argument r) = in-argument (step-reached s r)

  steps-reached : ∀ {t u} → t ⟶* u → Reaches u → Reaches t
  steps-reached done r = r
  steps-reached (step s rest) r = step-reached s (steps-reached rest r)

  -- A body may stay closed when nothing sought is behind it. A completed
  -- definition holds no metavariable and does not mention a later definition.
  module _ (closed : ∀ f → opened f ≡ false → Reaches (body f) → ⊥) where

    reached-found : ∀ {t} → Reaches t → Found t
    reached-found here = here
    reached-found (in-body {f} r) with opened f in eq
    ... | true = in-body eq (reached-found r)
    ... | false with closed f eq r
    ...   | ()
    reached-found (in-function r) = in-function (reached-found r)
    reached-found (in-argument r) = in-argument (reached-found r)

    -- What the walk does not find cannot occur in any reduct.
    not-found : ∀ {t u} → (Found t → ⊥) → t ⟶* u → Mentions u → ⊥
    not-found absent steps m =
      absent (reached-found (steps-reached steps (mentioned-reached m)))

-- The walk can leave out metavariables that are already known. If it finds no
-- other, every metavariable of every reduct is known.
module Known
  {Name : Set} (body : Name → Term Name) (opened known : Name → Bool)
  (closed : ∀ h → known h ≡ false → ∀ f → opened f ≡ false →
            Walk.Reaches body opened h (body f) → ⊥)
  where

  known-suffice : ∀ {t u} →
    (∀ h → known h ≡ false → Walk.Found body opened h t → ⊥) →
    ∀ h → Walk._⟶*_ body opened h t u → Walk.Mentions body opened h u →
    known h ≡ true
  known-suffice absent h steps m with known h in eq
  ... | true = refl
  ... | false
    with Walk.not-found body opened h (closed h eq) (absent h eq) steps m
  ...   | ()

-- The converse fails. The body of [constant] discards its argument, which the
-- walk still reads. A caller can only leave such a value to another check.
module Discarded where
  data Name : Set where
    constant result hidden : Name

  body : Name → Term Name
  body constant = name result
  body result = parameter
  body hidden = parameter

  open Walk body (λ _ → true) hidden
    using (Found; Mentions; _⟶_; unfold; in-argument; here)

  call : Term Name
  call = apply (name constant) (name hidden)

  evaluates : call ⟶ name result
  evaluates = unfold constant (name hidden)

  found : Found call
  found = in-argument here

  not-mentioned : Mentions (name result) → ⊥
  not-mentioned ()
