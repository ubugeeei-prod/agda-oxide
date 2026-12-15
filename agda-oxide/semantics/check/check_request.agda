{-# OPTIONS --safe --without-K #-}
module check_request where
open import Agda.Builtin.Equality using (_≡_; refl)

data Outcome : Set where
  checked lexical syntax-failed typing resource import-refused : Outcome
data Accepted : Outcome → Set where success : Accepted checked
data Empty : Set where

resource-never-accepted : Accepted resource → Empty
resource-never-accepted ()
typing-never-accepted : Accepted typing → Empty
typing-never-accepted ()
lexical-never-accepted : Accepted lexical → Empty
lexical-never-accepted ()

import-refusal-never-accepted : Accepted import-refused → Empty
import-refusal-never-accepted ()

data ImportReply : Set where missing loaded refused : ImportReply

resolve : ImportReply → ImportReply → ImportReply
resolve missing embedded = embedded
resolve loaded _ = loaded
resolve refused _ = refused

refusal-prevents-fallback : ∀ embedded → resolve refused embedded ≡ refused
refusal-prevents-fallback embedded = refl
