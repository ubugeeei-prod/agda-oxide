{-# OPTIONS --safe --without-K #-}

module numbered_variables where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A position of the context is a variable that Agda numbers, or a value or
-- inserted lambda that it does not.
data Position : Set where
  numbered hidden : Position

data Search : Set where
  found passed : ℕ → Search

deeper : Search → Search
deeper (found position) = found (suc position)
deeper (passed count) = passed count

one-more : Search → Search
one-more (found position) = found (suc position)
one-more (passed count) = passed (suc count)

search : List Position → ℕ → Search
search [] index = passed zero
search (numbered ∷ context) zero = found zero
search (numbered ∷ context) (suc index) = one-more (search context index)
search (hidden ∷ context) index = deeper (search context index)

count : List Position → ℕ
count [] = zero
count (numbered ∷ context) = suc (count context)
count (hidden ∷ context) = count context

-- An index past the numbered variables reports how many it passed, so the
-- caller goes on with the rest in the enclosing context.
past : ∀ context extra →
  search context (count context + extra) ≡ passed (count context)
past [] extra = refl
past (numbered ∷ context) extra rewrite past context extra = refl
past (hidden ∷ context) extra rewrite past context extra = refl
