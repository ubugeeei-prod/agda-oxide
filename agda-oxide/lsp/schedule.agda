{-# OPTIONS --safe --without-K #-}

module schedule where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

------------------------------------------------------------------------
-- A burst of changes checked once
--
-- A document state takes each change in turn, and a check is a function
-- of the state alone. The serial session checks after every change; a
-- session that read the burst ahead applies every change and checks once.
-- Both reach the same state, and the last report each publishes is the
-- same, so a client that keeps the latest diagnostics shows the same
-- thing. The coalesced session checks at most once.

module Burst {State Change Report : Set}
  (apply : State → Change → State) (check : State → Report) where

  final : State → List Change → State
  final state [] = state
  final state (change ∷ rest) = final (apply state change) rest

  serial : State → List Change → List Report
  serial state [] = []
  serial state (change ∷ rest) =
    check (apply state change) ∷ serial (apply state change) rest

  coalesced : State → List Change → List Report
  coalesced state [] = []
  coalesced state (change ∷ rest) = check (final state (change ∷ rest)) ∷ []

  -- The diagnostics a client shows: the last report, or what it had.
  shown : Report → List Report → Report
  shown before [] = before
  shown before (report ∷ rest) = shown report rest

  same-shown : ∀ state changes before →
    shown before (serial state changes) ≡ shown before (coalesced state changes)
  same-shown state [] before = refl
  same-shown state (change ∷ []) before = refl
  same-shown state (change ∷ next ∷ rest) before =
    same-shown (apply state change) (next ∷ rest) (check (apply state change))

  -- What the coalesced session publishes was also published serially:
  -- the last serial report is the check of the final state.
  last-is-final : ∀ state change rest before →
    shown before (serial state (change ∷ rest))
      ≡ check (final state (change ∷ rest))
  last-is-final state change rest before =
    same-shown state (change ∷ rest) before

  data AtMostOne : List Report → Set where
    none : AtMostOne []
    one : ∀ report → AtMostOne (report ∷ [])

  checks-at-most-once : ∀ state changes → AtMostOne (coalesced state changes)
  checks-at-most-once state [] = none
  checks-at-most-once state (change ∷ rest) =
    one (check (final state (change ∷ rest)))

------------------------------------------------------------------------
-- Cancelling a queued request
--
-- A [$/cancelRequest] marks the queued requests with its id. Marking
-- neither drops nor reorders a message, and a marked request is answered
-- as cancelled.

data Message : Set where
  request : Nat → Bool → Message
  other : Message

_or_ : Bool → Bool → Bool
true or _ = true
false or value = value

mark : Nat → Message → Message
mark id (request queued cancelled) = request queued (cancelled or (queued == id))
mark id other = other

cancel : Nat → List Message → List Message
cancel id [] = []
cancel id (message ∷ rest) = mark id message ∷ cancel id rest

-- The shape of a queue: which messages are requests with which ids.
data Shape : Set where
  asks : Nat → Shape
  tells : Shape

shape : Message → Shape
shape (request id _) = asks id
shape other = tells

shapes : List Message → List Shape
shapes [] = []
shapes (message ∷ rest) = shape message ∷ shapes rest

keeps-shape : ∀ id message → shape (mark id message) ≡ shape message
keeps-shape id (request queued cancelled) = refl
keeps-shape id other = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a a′ b b′} →
  a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
cong₂ f refl refl = refl

keeps-order : ∀ id messages → shapes (cancel id messages) ≡ shapes messages
keeps-order id [] = refl
keeps-order id (message ∷ rest) =
  cong₂ _∷_ (keeps-shape id message) (keeps-order id rest)

same-id : ∀ id → (id == id) ≡ true
same-id zero = refl
same-id (suc id) = same-id id

cancelled : Message → Bool
cancelled (request _ value) = value
cancelled other = false

marks-its-request : ∀ id before →
  cancelled (mark id (request id before)) ≡ true
marks-its-request id true = refl
marks-its-request id false = same-id id
