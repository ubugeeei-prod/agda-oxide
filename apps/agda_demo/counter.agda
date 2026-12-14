{-# OPTIONS --safe --without-K #-}

-- A counter written in the Elm architecture. The page's host renders the
-- compiled view, turns each click into a message and calls update; this
-- module stays safe and has no foreign bindings.
module counter where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.String using (String; primShowNat; primStringAppend)

data Attribute (M : Set) : Set where
  class : String → Attribute M
  on-click : M → Attribute M

data Html (M : Set) : Set where
  text : String → Html M
  element : String → List (Attribute M) → List (Html M) → Html M

data Message : Set where
  increment decrement reset : Message

record Model : Set where
  constructor model
  field
    count : Nat
    clicks : Nat

open Model using (count; clicks)

init : Model
init = model 0 0

update : Message → Model → Model
update increment (model n k) = model (suc n) (suc k)
update decrement (model n k) = model (n - 1) (suc k)
update reset (model n k) = model 0 (suc k)

_++_ : String → String → String
_++_ = primStringAppend

infixr 5 _++_

button : String → Message → Html Message
button label message =
  element "button" (on-click message ∷ []) (text label ∷ [])

view : Model → Html Message
view m =
  element "section" (class "counter" ∷ [])
    ( element "output" [] (text (primShowNat (count m)) ∷ [])
    ∷ button "−" decrement
    ∷ button "+" increment
    ∷ button "Reset" reset
    ∷ element "p" []
        (text ("Rendered by Agda compiled to JavaScript after "
               ++ primShowNat (clicks m) ++ " clicks.") ∷ [])
    ∷ [])

-- The page relies on these, and the checker proves them.

reset-clears : ∀ m → count (update reset m) ≡ 0
reset-clears (model n k) = refl

every-message-counts : ∀ message m → clicks (update message m) ≡ suc (clicks m)
every-message-counts increment (model n k) = refl
every-message-counts decrement (model n k) = refl
every-message-counts reset (model n k) = refl

decrement-after-increment : ∀ m → count (update decrement (update increment m)) ≡ count m
decrement-after-increment (model n k) = minus-one n
  where
    minus-one : ∀ n → (suc n - 1) ≡ n
    minus-one zero = refl
    minus-one (suc n) = refl
