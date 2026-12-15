let sized = "{-# OPTIONS --sized-types #-}\n"

let naturals =
  {|open import Agda.Builtin.Size
data SNat : Size → Set where
  zero : {i : Size} → SNat (↑ i)
  suc  : {i : Size} → SNat i → SNat (↑ i)
|}

let streams =
  {|open import Agda.Builtin.Size
record Stream (i : Size) (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : {j : Size< i} → Stream j A
open Stream
|}

let postulated =
  {|open import Agda.Builtin.Size
postulate
  P : Size → Set
  f : Size → Size
|}

let thunks =
  {|open import Agda.Builtin.Size
record Thunk (F : Size → Set) (i : Size) : Set where
  coinductive
  field force : {j : Size< i} → F j
open Thunk
data Conat (i : Size) : Set where
  zero : Conat i
  suc  : Thunk Conat i → Conat i
|}

let invariant = "open import Agda.Builtin.Size\npostulate P : Size → Set\n"
