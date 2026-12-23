{-# OPTIONS --safe --without-K #-}

module lossless_dump where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import dump_rows using (remaining)

-- A dump appends the pieces of its header, tree, diagnostics, and concrete
-- section to one buffer. It is complete, or it is refused as a whole.
mutual
  dump : Nat → List Nat → Maybe Nat
  dump budget [] = just budget
  dump budget (piece ∷ pieces) = continue (remaining budget piece) pieces

  continue : Maybe Nat → List Nat → Maybe Nat
  continue nothing pieces = nothing
  continue (just budget) pieces = dump budget pieces

remaining-more : ∀ budget piece left more →
  remaining budget piece ≡ just left →
  remaining (budget + more) piece ≡ just (left + more)
remaining-more budget zero .budget more refl = refl
remaining-more zero (suc piece) left more ()
remaining-more (suc budget) (suc piece) left more fits =
  remaining-more budget piece left more fits

-- A dump that fits a budget also fits every larger one, and leaves exactly
-- the additional bytes unused.
dump-more : ∀ budget pieces left more →
  dump budget pieces ≡ just left →
  dump (budget + more) pieces ≡ just (left + more)
dump-more budget [] .budget more refl = refl
dump-more budget (piece ∷ pieces) left more fits
  with remaining budget piece in after
dump-more budget (piece ∷ pieces) left more () | nothing
dump-more budget (piece ∷ pieces) left more fits | just rest
  rewrite remaining-more budget piece rest more after =
  dump-more rest pieces left more fits

_ : dump 9 (4 ∷ 5 ∷ []) ≡ just 0
_ = refl

_ : dump 8 (4 ∷ 5 ∷ []) ≡ nothing
_ = refl
