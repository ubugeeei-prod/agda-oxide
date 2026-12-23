{-# OPTIONS --safe --without-K #-}

module generalized_holes where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A hole left open in the body may depend on the generalized argument. A
-- wider hole takes it as well, and the original is a fibre of the wider.
module _ {a b c : Level} {Outer : Set a} {Argument : Outer → Set b}
         {Result : Set c} where

  Hole Wider : Set _
  Hole = Outer → Result
  Wider = (o : Outer) → Argument o → Result

  at : (∀ o → Argument o) → Wider → Hole
  at argument wider o = wider o (argument o)

  weaken : Hole → Wider
  weaken hole o _ = hole o

  -- Nothing that solved the original is lost.
  solution : (argument : ∀ o → Argument o) (hole : Hole) →
             at argument (weaken hole) ≡ hole
  solution argument hole = refl
