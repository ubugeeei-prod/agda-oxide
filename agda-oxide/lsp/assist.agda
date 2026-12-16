{-# OPTIONS --safe --without-K #-}
module assist where

-- A model of `suggest` and `explain` in assist.ml. The suggester is off,
-- misconfigured, or on; the host may lack a provider. The proofs show that
-- no provider is asked unless the suggester is on and the host has one,
-- that every fill is a suggestion the checker accepted, and that every
-- explanation is marked unverified. The provider, the checker and the JSON
-- are abstract.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)

data State : Set where
  off invalid on : State

data Answer (Term : Set) : Set where
  refused : Answer Term
  fills   : List Term → Bool → Answer Term   -- the fills and `verified`

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

checked : ∀ {Term : Set} → (Term → Bool) → List Term → List Term
checked accepts [] = []
checked accepts (t ∷ ts) with accepts t
... | true = t ∷ checked accepts ts
... | false = checked accepts ts

-- `asked` says whether the provider was run.
answer : ∀ {Term : Set} → State → Bool → (Term → Bool) → List Term → Answer Term
answer on true accepts proposals = fills (checked accepts proposals) false
answer on false accepts proposals = refused
answer off has accepts proposals = refused
answer invalid has accepts proposals = refused

asked : State → Bool → Bool
asked on true = true
asked on false = false
asked off has = false
asked invalid has = false

data Enabled : State → Bool → Set where
  enabled : Enabled on true

-- No provider runs unless the suggester is on and the host has one.
only-when-on : ∀ state has → asked state has ≡ true → Enabled state has
only-when-on on true refl = enabled
only-when-on on false ()
only-when-on off has ()
only-when-on invalid has ()

Accepted : ∀ {Term : Set} → (Term → Bool) → Term → Set
Accepted accepts t = accepts t ≡ true

checked-accepted : ∀ {Term : Set} (accepts : Term → Bool) proposals →
                   All (Accepted accepts) (checked accepts proposals)
checked-accepted accepts [] = []
checked-accepted accepts (t ∷ ts) with accepts t in equal
... | true = equal ∷ checked-accepted accepts ts
... | false = checked-accepted accepts ts

-- Every fill was accepted, and the answer is never marked verified.
data Sound {Term : Set} (accepts : Term → Bool) : Answer Term → Set where
  nothing : Sound accepts refused
  checked-fills : ∀ {ts} → All (Accepted accepts) ts → Sound accepts (fills ts false)

sound : ∀ {Term : Set} state has (accepts : Term → Bool) proposals →
        Sound accepts (answer state has accepts proposals)
sound on true accepts proposals = checked-fills (checked-accepted accepts proposals)
sound on false accepts proposals = nothing
sound off has accepts proposals = nothing
sound invalid has accepts proposals = nothing
