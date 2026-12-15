let nat = {|
data N : Set where
  z : N
  s : N → N
{-# BUILTIN NATURAL N #-}
|}

let bool =
  {|
data B : Set where
  ff tt : B
{-# BUILTIN BOOL B #-}
{-# BUILTIN TRUE tt #-}
{-# BUILTIN FALSE ff #-}
|}

let equality = {|
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
|}

let strict_type =
  "∀ {a b : Level} {A : Set a} {B : A → Set b} (x : A) → ((y : A) → B y) → B x"
