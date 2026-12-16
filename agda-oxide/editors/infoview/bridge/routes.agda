{-# OPTIONS --safe --without-K #-}

module routes where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- The loopback server's decision for one request. The page itself is
-- public; the event stream and messages carry the session, so they need
-- the server's own host, a same-site origin, and the session's token.

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data Path : Set where
  page events rpc unknown : Path

data Outcome : Set where
  serve-page open-stream accept-message refuse : Outcome

record Checks : Set where
  constructor checks
  field
    own-host : Bool
    same-site : Bool
    token : Bool

open Checks using (own-host; same-site; token)

route : Checks → Path → Outcome
route (checks false _ _) _ = refuse
route (checks true false _) _ = refuse
route (checks true true _) page = serve-page
route (checks true true true) events = open-stream
route (checks true true false) events = refuse
route (checks true true true) rpc = accept-message
route (checks true true false) rpc = refuse
route (checks true true _) unknown = refuse

Authorized : Checks → Set
Authorized c = (own-host c ≡ true) × ((same-site c ≡ true) × (token c ≡ true))

stream-authorized : ∀ c → route c events ≡ open-stream → Authorized c
stream-authorized (checks false _ _) ()
stream-authorized (checks true false _) ()
stream-authorized (checks true true true) refl = refl , (refl , refl)
stream-authorized (checks true true false) ()

message-authorized : ∀ c → route c rpc ≡ accept-message → Authorized c
message-authorized (checks false _ _) ()
message-authorized (checks true false _) ()
message-authorized (checks true true true) refl = refl , (refl , refl)
message-authorized (checks true true false) ()

-- A foreign host reaches nothing, not even the page.
foreign-refused : ∀ o t p → route (checks false o t) p ≡ refuse
foreign-refused o t p = refl
