{-# OPTIONS --safe --without-K #-}

module sizes where

open import sizes_polarities
  using (Polarity; co; contra; inv; non; module Polarity; _∘_; _⊓_; flip;
         flip-involutive; flip-is-contravariance; ∘-identityˡ; ∘-identityʳ;
         ∘-assoc; ⊓-comm) public
