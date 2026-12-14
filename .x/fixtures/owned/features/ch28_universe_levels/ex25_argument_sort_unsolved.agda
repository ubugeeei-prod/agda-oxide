-- feature: universe_levels/polymorphism
-- expect: reject
-- agda-error: [UnsolvedConstraints]
-- Without `P K`, the type of `K` is only known to be some sort. The
-- universe check of the constructor waits on that sort and does not
-- choose `Set` for it, so the sort stays unsolved.
module ch28_universe_levels.ex25_argument_sort_unsolved where

data List (A : Set) : Set where
  [] : List A

data T : Set₁ where
  t : ∀ {A K} → (A → K) → List A → T
