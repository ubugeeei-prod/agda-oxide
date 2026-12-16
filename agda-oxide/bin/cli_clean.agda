{-# OPTIONS --safe --without-K #-}

module cli_clean where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A file is removed only when its extension is one that ag2o build
-- writes and its first bytes carry the marker of that kind of artifact.
data Extension : Set where
  js mjs d-ts d-mts wasm other : Extension

data Header : Set where
  module-line trusted-then-module glue-declaration wasm-section unmarked : Header

candidate : Extension → Bool
candidate other = false
candidate _ = true

marked : Extension → Header → Bool
marked other _ = false
marked wasm wasm-section = true
marked wasm _ = false
marked _ module-line = true
marked mjs trusted-then-module = true
marked d-mts glue-declaration = true
marked _ _ = false

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ _ = false

generated : Extension → Header → Bool
generated e h = candidate e ∧ marked e h

-- An unmarked file is never generated, whatever its extension.
unmarked-kept : ∀ e → generated e unmarked ≡ false
unmarked-kept js = refl
unmarked-kept mjs = refl
unmarked-kept d-ts = refl
unmarked-kept d-mts = refl
unmarked-kept wasm = refl
unmarked-kept other = refl

-- Trusted bindings mark only an .mjs module.
trusted-only-mjs : generated js trusted-then-module ≡ false
trusted-only-mjs = refl

-- A WebAssembly module needs its own section, not a JavaScript line.
wasm-needs-section : generated wasm module-line ≡ false
wasm-needs-section = refl
