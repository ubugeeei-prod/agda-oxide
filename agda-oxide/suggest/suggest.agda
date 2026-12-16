{-# OPTIONS --safe --without-K #-}
module suggest where

-- A model of the opt-in rules in suggest.ml. A configuration without a
-- command disables the suggester, and a request includes the goal's context
-- and the nearby source only when the configuration enables them. The
-- proofs show that a disabled configuration never yields a provider call
-- and that a field the user did not enable never appears in a request.
-- They do not cover JSON rendering, the byte budgets, or the provider.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

data Field : Set where
  goal context source diagnostic : Field

record Config : Set where
  constructor config
  field
    command      : List Bool   -- the words, abstractly
    send-context : Bool
    send-source  : Bool

-- `parse_config`: no command words, no suggester.
enabled : Config → Maybe Config
enabled (config [] c s) = nothing
enabled (config (w ∷ ws) c s) = just (config (w ∷ ws) c s)

when : Bool → Field → List Field → List Field
when true f fs = f ∷ fs
when false f fs = fs

-- The fields `request` writes.
fields : Config → List Field
fields (config words c s) = goal ∷ when c context (when s source (diagnostic ∷ []))

data ⊥ : Set where

data _∉_ (f : Field) : List Field → Set where
  none : f ∉ []
  skip : ∀ {g gs} → (f ≡ g → ⊥) → f ∉ gs → f ∉ (g ∷ gs)

-- A configuration without a command is never enabled.
disabled : ∀ c s → enabled (config [] c s) ≡ nothing
disabled c s = refl

-- Context the user did not enable is never sent.
no-context : ∀ words s → context ∉ fields (config words false s)
no-context words true =
  skip (λ ()) (skip (λ ()) (skip (λ ()) none))
no-context words false = skip (λ ()) (skip (λ ()) none)

-- Source the user did not enable is never sent.
no-source : ∀ words c → source ∉ fields (config words c false)
no-source words true = skip (λ ()) (skip (λ ()) (skip (λ ()) none))
no-source words false = skip (λ ()) (skip (λ ()) none)
