{-# OPTIONS --safe --without-K #-}

module builder where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Type : Set where
  any i32 i64 f64 : Type

same : Type → Type → Bool
same any any = true
same i32 i32 = true
same i64 i64 = true
same f64 f64 = true
same _ _ = false

-- [finish] writes a function's locals as groups of a count and a type.
record Group : Set where
  constructor _of_
  field
    count : Nat
    type : Type

group : List Type → List Group
extend : Type → List Group → List Group
join : Bool → Type → Nat → Type → List Group → List Group

group [] = []
group (t ∷ ts) = extend t (group ts)

extend t [] = 1 of t ∷ []
extend t (n of u ∷ rest) = join (same t u) t n u rest

join true t n _ rest = suc n of t ∷ rest
join false t n u rest = 1 of t ∷ n of u ∷ rest

repeat : Nat → Type → List Type → List Type
repeat zero _ ts = ts
repeat (suc n) t ts = t ∷ repeat n t ts

ungroup : List Group → List Type
ungroup [] = []
ungroup (n of t ∷ rest) = repeat n t (ungroup rest)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong _ refl = refl

-- A decoder reads back every local in order, so its index stays the one
-- that [local] handed out.
extends : ∀ t groups → ungroup (extend t groups) ≡ t ∷ ungroup groups
extends t [] = refl
extends any (n of any ∷ rest) = refl
extends any (n of i32 ∷ rest) = refl
extends any (n of i64 ∷ rest) = refl
extends any (n of f64 ∷ rest) = refl
extends i32 (n of any ∷ rest) = refl
extends i32 (n of i32 ∷ rest) = refl
extends i32 (n of i64 ∷ rest) = refl
extends i32 (n of f64 ∷ rest) = refl
extends i64 (n of any ∷ rest) = refl
extends i64 (n of i32 ∷ rest) = refl
extends i64 (n of i64 ∷ rest) = refl
extends i64 (n of f64 ∷ rest) = refl
extends f64 (n of any ∷ rest) = refl
extends f64 (n of i32 ∷ rest) = refl
extends f64 (n of i64 ∷ rest) = refl
extends f64 (n of f64 ∷ rest) = refl

round-trip : ∀ types → ungroup (group types) ≡ types
round-trip [] = refl
round-trip (t ∷ ts) rewrite extends t (group ts) = cong (t ∷_) (round-trip ts)
