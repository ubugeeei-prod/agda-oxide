{-# OPTIONS --safe --without-K #-}

-- The values that may cross the network between server and client.
--
-- A server function's argument and result need a `Serial` instance: an
-- encoding into JSON-like data with a decoder that inverts it. Functions,
-- cells and signals have no instance, so exposing a server function that
-- takes or returns one is a type error.
module ui.wire where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl; cong)
open import prelude.list using (List; []; _∷_)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using (ℕ)
open import prelude.string using (String)
open import prelude.logic using (⊤; tt; _×_; _,_)

data Json : Set where
  null : Json
  boolean : Bool → Json
  number : ℕ → Json
  string : String → Json
  array : List Json → Json

record Serial (A : Set) : Set where
  field
    encode : A → Json
    decode : Json → Maybe A
    -- The server reads back exactly what the client sent.
    round-trip : ∀ x → decode (encode x) ≡ just x

open Serial public using (encode; decode; round-trip)

cons-maybe : ∀ {A : Set} → Maybe A → Maybe (List A) → Maybe (List A)
cons-maybe (just x) (just xs) = just (x ∷ xs)
cons-maybe _ _ = nothing

decode-list : ∀ {A : Set} → (Json → Maybe A) → List Json → Maybe (List A)
decode-list d [] = just []
decode-list d (j ∷ js) = cons-maybe (d j) (decode-list d js)

instance
  serial-⊤ : Serial ⊤
  serial-⊤ = record
    { encode = λ _ → null
    ; decode = λ { null → just tt ; _ → nothing }
    ; round-trip = λ _ → refl
    }

  serial-Bool : Serial Bool
  serial-Bool = record
    { encode = boolean
    ; decode = λ { (boolean b) → just b ; _ → nothing }
    ; round-trip = λ _ → refl
    }

  serial-ℕ : Serial ℕ
  serial-ℕ = record
    { encode = number
    ; decode = λ { (number n) → just n ; _ → nothing }
    ; round-trip = λ _ → refl
    }

  serial-String : Serial String
  serial-String = record
    { encode = string
    ; decode = λ { (string s) → just s ; _ → nothing }
    ; round-trip = λ _ → refl
    }

  serial-List : ∀ {A : Set} ⦃ _ : Serial A ⦄ → Serial (List A)
  serial-List ⦃ s ⦄ = record
    { encode = λ xs → array (encode-all xs)
    ; decode = λ { (array js) → decode-list (decode s) js ; _ → nothing }
    ; round-trip = λ xs → back xs
    }
    where
    encode-all : List _ → List Json
    encode-all [] = []
    encode-all (x ∷ xs) = encode s x ∷ encode-all xs
    back : ∀ xs → decode-list (decode s) (encode-all xs) ≡ just xs
    back [] = refl
    back (x ∷ xs) = step (decode s (encode s x)) (round-trip s x)
      (decode-list (decode s) (encode-all xs)) (back xs)
      where
      step : ∀ m → m ≡ just x → ∀ ms → ms ≡ just xs →
        cons-maybe m ms ≡ just (x ∷ xs)
      step _ refl _ refl = refl
