{-# OPTIONS --without-K #-}

-- A program the backend's tests run under Node: the host calls `main()`.
module ffi_js.hello where

open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.String using (String; primShowNat; primStringAppend)
open import Agda.Builtin.Unit using (⊤)
open import ffi_js.effect using (JS; pure; _>>=_; _>>_)
open import ffi_js.console using (log)

count : Nat → JS ⊤
count 0 = pure _
count (suc n) = count n >> log (primStringAppend "line " (primShowNat (suc n)))

main : JS ⊤
main = log "hello from Agda" >> count 3
