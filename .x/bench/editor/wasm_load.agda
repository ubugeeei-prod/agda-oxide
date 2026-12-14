{-# OPTIONS --safe --without-K #-}

-- The rope's load for a Wasm GC build, which a host cannot hand an Agda
-- list: `no-chunks` and `chunk` build the list of chunks, and `units` and
-- `lines` read the loaded rope back. `wasm_load.mjs` drives it.
module wasm_load where

open import Agda.Builtin.String using (String)
open import prelude.list using (List; []; _∷_)
open import prelude.nat using (ℕ)
open import editor.rope using (Rope; of-strings; size; breaks)

nil : List String
nil = []

chunk : String → List String → List String
chunk s ss = s ∷ ss

load : List String → Rope
load = of-strings

units : Rope → ℕ
units = size

lines : Rope → ℕ
lines = breaks
