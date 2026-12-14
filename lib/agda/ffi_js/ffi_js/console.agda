{-# OPTIONS --without-K #-}

-- The console of the JavaScript host. Trusted bindings, as in
-- `ffi_js.effect`.
module ffi_js.console where

open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit using (⊤)
open import ffi_js.effect using (JS)

postulate
  log : String → JS ⊤
  error : String → JS ⊤

{-# COMPILE JS log = s => () => { console.log(s); } #-}
{-# COMPILE JS error = s => () => { console.error(s); } #-}
{-# COMPILE WASM log = action any -> unit | (s) => { console.log(s); } #-}
{-# COMPILE WASM error = action any -> unit | (s) => { console.error(s); } #-}
