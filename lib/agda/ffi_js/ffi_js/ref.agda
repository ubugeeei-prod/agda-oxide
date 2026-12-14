{-# OPTIONS --without-K #-}

-- Mutable references of the host, for runtimes written in Agda. Trusted
-- bindings, as in `ffi_js.effect`. The Wasm backend keeps a reference in
-- the module as a one-element array (decision 1366).
module ffi_js.ref where

open import Agda.Builtin.Unit using (⊤)
open import ffi_js.effect using (JS)

postulate
  Ref : Set → Set
  new : {A : Set} → A → JS (Ref A)
  get : {A : Set} → Ref A → JS A
  put : {A : Set} → Ref A → A → JS ⊤

{-# COMPILE JS Ref = undefined #-}
{-# COMPILE JS new = _ => v => () => ({ v }) #-}
{-# COMPILE JS get = _ => r => () => r.v #-}
{-# COMPILE JS put = _ => r => v => () => { r.v = v; } #-}

{-# COMPILE WASM Ref = erased #-}
{-# COMPILE WASM new = new-ref #-}
{-# COMPILE WASM get = get-ref #-}
{-# COMPILE WASM put = set-ref #-}
