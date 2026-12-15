{-# OPTIONS --safe --without-K #-}

module assembly where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import wasm_emit using (+-suc)

-- The code section starts indexing its bodies at zero. The module's
-- function space places imports before every defined function.
function-index : Nat → Nat → Nat
function-index imports body = imports + body

next-body : (imports body : Nat) →
  function-index imports (suc body) ≡ suc (function-index imports body)
next-body imports body = +-suc imports body

first-defined : function-index 3 0 ≡ 3
first-defined = refl
