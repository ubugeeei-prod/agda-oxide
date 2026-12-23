{-# OPTIONS --safe --without-K #-}

module sealed_blocks where

open import Agda.Builtin.Nat using (suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An opaque block is a number, and unfolds a list of blocks.

_or_ : Bool → Bool → Bool
true or _ = true
false or b = b

or-true : ∀ b → b or true ≡ true
or-true true = refl
or-true false = refl

or-assoc : ∀ a b c → (a or b) or c ≡ a or (b or c)
or-assoc true b c = refl
or-assoc false b c = refl

member : ℕ → List ℕ → Bool
member block [] = false
member block (other ∷ blocks) = (block == other) or member block blocks

_++_ : List ℕ → List ℕ → List ℕ
[] ++ later = later
(block ∷ blocks) ++ later = block ∷ (blocks ++ later)

member-++ : ∀ block first later →
  member block (first ++ later) ≡ member block first or member block later
member-++ block [] later = refl
member-++ block (other ∷ first) later
  rewrite member-++ block first later
        | or-assoc (block == other) (member block first) (member block later)
  = refl

-- A new block unfolds itself, what its parent unfolds, and what the blocks
-- of the names in its unfolding clauses unfold.
unfolds : ℕ → (parent : List ℕ) → (names : List (List ℕ)) → List ℕ
unfolds block parent [] = block ∷ parent
unfolds block parent (name ∷ names) = name ++ unfolds block parent names

-- Adding a name never takes an unfolding away.
unfolds-grows : ∀ other block parent name names →
  member other (unfolds block parent names) ≡ true →
  member other (unfolds block parent (name ∷ names)) ≡ true
unfolds-grows other block parent name names found
  rewrite member-++ other name (unfolds block parent names) | found =
    or-true (member other name)

==-refl : ∀ n → (n == n) ≡ true
==-refl 0 = refl
==-refl (suc n) = ==-refl n

unfolds-itself : ∀ block parent names →
  member block (unfolds block parent names) ≡ true
unfolds-itself block parent [] rewrite ==-refl block = refl
unfolds-itself block parent (name ∷ names) =
  unfolds-grows block block parent name names
    (unfolds-itself block parent names)

unfolds-parent : ∀ other block parent names → member other parent ≡ true →
  member other (unfolds block parent names) ≡ true
unfolds-parent other block parent [] found rewrite found =
  or-true (other == block)
unfolds-parent other block parent (name ∷ names) found =
  unfolds-grows other block parent name names
    (unfolds-parent other block parent names found)

-- Name resolution, warnings, and reduction through seals are covered by the
-- executable cases.
