{-# OPTIONS --safe --without-K #-}

module cursor where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import joined using (List; []; _∷_)

-- What the attempts so far have found: the furthest failure and whether a
-- hole ended at a part that could also continue it.
record Found : Set where
  constructor _,_
  field
    furthest : ℕ
    collided : Bool

open Found using (furthest; collided)

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

_∨_ : Bool → Bool → Bool
true ∨ b = true
false ∨ b = b

⊔-assoc : ∀ a b c → (a ⊔ b) ⊔ c ≡ a ⊔ (b ⊔ c)
⊔-assoc zero b c = refl
⊔-assoc (suc a) zero c = refl
⊔-assoc (suc a) (suc b) zero = refl
⊔-assoc (suc a) (suc b) (suc c) rewrite ⊔-assoc a b c = refl

⊔-zero : ∀ a → a ⊔ zero ≡ a
⊔-zero zero = refl
⊔-zero (suc a) = refl

∨-assoc : ∀ a b c → (a ∨ b) ∨ c ≡ a ∨ (b ∨ c)
∨-assoc true b c = refl
∨-assoc false b c = refl

∨-false : ∀ a → a ∨ false ≡ a
∨-false true = refl
∨-false false = refl

note : Found → Found → Found
note (m , a) (n , b) = (m ⊔ n) , (a ∨ b)

nothing : Found
nothing = zero , false

note-assoc : ∀ a b c → note (note a b) c ≡ note a (note b c)
note-assoc (l , a) (m , b) (n , c)
  rewrite ⊔-assoc l m n | ∨-assoc a b c = refl

note-nothing : ∀ a → note a nothing ≡ a
note-nothing (m , a) rewrite ⊔-zero m | ∨-false a = refl

-- Parsing notes one event after another.
parse : List Found → Found → Found
parse [] found = found
parse (event ∷ events) found = parse events (note found event)

-- The first parse of an expression starts from nothing, and its outcome is
-- noted in what was found before. A replay notes the same outcome, so both
-- leave what parsing in place would have left.
replay : ∀ events before →
  note before (parse events nothing) ≡ parse events before
replay events before = from events before nothing (note-nothing before)
  where
  from : ∀ events before middle {start} → note before middle ≡ start →
    note before (parse events middle) ≡ parse events start
  from [] before middle same = same
  from (event ∷ events) before middle refl =
    from events before (note middle event) (sym-assoc before middle event)
    where
    sym-assoc : ∀ a b c → note a (note b c) ≡ note (note a b) c
    sym-assoc a b c rewrite note-assoc a b c = refl
