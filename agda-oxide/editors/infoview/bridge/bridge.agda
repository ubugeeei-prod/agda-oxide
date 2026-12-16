{-# OPTIONS --safe --without-K #-}

module bridge where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Pages share the editor's session. The bridge forwards a page's request
-- under a fresh id and remembers which page asked under which id, so the
-- answer returns to that page with that id. Pages may only query: they
-- never change documents or end the session.

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data Method : Set where
  extension-query navigation : Method
  command : Bool → Method  -- whether the session advertises it
  open-infoview cursor-notice lifecycle document-change : Method

forwarded : Method → Bool
forwarded extension-query = true
forwarded navigation = true
forwarded (command advertised) = advertised
forwarded open-infoview = false
forwarded cursor-notice = false
forwarded lifecycle = false
forwarded document-change = false

data Changes-session : Method → Set where
  ends : Changes-session lifecycle
  edits : Changes-session document-change

never-forwarded : ∀ m → Changes-session m → forwarded m ≡ false
never-forwarded lifecycle ends = refl
never-forwarded document-change edits = refl

-- The pending table maps a bridge id to the page and its own id.
Entry : Set
Entry = Nat × (Nat × Nat)

lookup : Nat → List Entry → Maybe (Nat × Nat)
lookup key [] = nothing
lookup key ((k , answer) ∷ rest) with key == k
... | true = just answer
... | false = lookup key rest

data Fresh (key : Nat) : List Entry → Set where
  [] : Fresh key []
  _∷_ : ∀ {k a rest} → (key == k) ≡ false → Fresh key rest → Fresh key ((k , a) ∷ rest)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- The answer to a forwarded request goes back to the page that asked.
returns : ∀ key page id table → lookup key ((key , (page , id)) ∷ table) ≡ just (page , id)
returns key page id table with key == key | ==-refl key
... | true | refl = refl

-- A fresh id does not answer for another page's request.
unanswered : ∀ key table → Fresh key table → lookup key table ≡ nothing
unanswered key [] [] = refl
unanswered key ((k , a) ∷ rest) (different ∷ fresh) with key == k
unanswered key ((k , a) ∷ rest) (() ∷ fresh) | true
... | false = unanswered key rest fresh
