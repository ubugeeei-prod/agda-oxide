{-# OPTIONS --safe --without-K #-}

module eval_fibres where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import eval_faces using (module FaceSystems)
open import eval_glue using (module GlueComposition)
open FaceSystems using (T; or; pick; pick-cases)
open GlueComposition using (Kan)
open Kan using (hcomp; face)

-- Vertex specification of the correction after extending a partial fibre.
-- The input path runs from the image of the point to the transported
-- base. On the transport extent the extension preserves the given
-- constant path. The two walls therefore meet, and the corrected base
-- still agrees with the original target on either face.
module Correction {A B : Set} (map : A → B) (target : B) (K : Kan B)
                  (destination extent : Bool) where

  record Fibre : Set where
    field
      point : A
      path : Bool → B
      start : path false ≡ map point
      end : path true ≡ target

  open Fibre using (point; path; start; end)

  module _ (extension : T destination → Fibre)
           (fixed : ∀ d → T extent → ∀ i → path (extension d) i ≡ target) where

    image : Bool → T destination → B
    image i d = path (extension d) i

    constant : T extent → B
    constant _ = target

    wall : Bool → T (or destination extent) → B
    wall i = pick destination extent (image i) constant

    coherent : ∀ i d e → image i d ≡ constant e
    coherent i d e = fixed d e i

    wall-start : ∀ d → image false d ≡ map (point (extension d))
    wall-start d = start (extension d)

    corrected : B
    corrected = hcomp K (or destination extent) wall target

    boundary : T (or destination extent) → corrected ≡ target
    boundary o with face K (or destination extent) wall target o
    ... | eq = trans eq (pick-cases destination extent (image true) constant o
                           (λ d → end (extension d)) (λ _ → refl))
      where
        trans : ∀ {x y z : B} → x ≡ y → y ≡ z → x ≡ z
        trans refl p = p
