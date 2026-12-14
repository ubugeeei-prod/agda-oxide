{-# OPTIONS --without-K --erasure #-}

-- The markup counter and the keyed todo list, mounted by the UI runtime
-- written in Agda (`ffi_ui.run`). The page loads this module twice: built
-- with --target wasm, where the signal graph and reconciliation run in
-- Wasm, and built with --target js, as the differential the browser tests
-- compare against.
module wasm_demos where

open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit using (⊤)
open import ffi_js.effect using (JS)
import html_counter
import keyed_todos
open import ffi_ui.run html_counter.Backend using () renaming (start to start-counter)
open import ffi_ui.run keyed_todos.Backend using () renaming (start to start-todos)

counter-at : String → JS ⊤
counter-at id = start-counter id html_counter.counter

todos-at : String → JS ⊤
todos-at id = start-todos id keyed_todos.todos
