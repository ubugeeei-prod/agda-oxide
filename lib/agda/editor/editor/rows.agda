{-# OPTIONS --safe --without-K #-}

-- Visual rows of wrapped text, as a summary that a tree can cache per node.
--
-- When lines wrap, a line of n code units takes `rows-of n` rows, for
-- example ⌈n / columns⌉ and at least one. The rows of a text are not the
-- sum of the rows of its parts, because the line that crosses the boundary
-- wraps as a whole. A summary therefore keeps the lengths of the first and
-- the last line apart from the rows of the lines between, and two summaries
-- combine by joining the last line of one with the first line of the other.
-- `combine` is associative with `flat 0` as its unit, and `summary` is a
-- homomorphism from concatenation, so a node's cache is the combination of
-- its children's.
module editor.rows where

open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.equality using (sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; +-suc; +-identityʳ)
open import editor.list_facts using (_∙_)
open import editor.units using (is-break)

-- The summary of a text: `flat n` has no break and n units; `lines k f i l`
-- has suc k breaks, a first line of f units, i rows of the lines between
-- the first and the last break, and a last line of l units.
data Summary : Set where
  flat : ℕ → Summary
  lines : ℕ → ℕ → ℕ → ℕ → Summary

module wrapped (rows-of : ℕ → ℕ) where

  combine : Summary → Summary → Summary
  combine (flat m) (flat n) = flat (m + n)
  combine (flat m) (lines k f i l) = lines k (m + f) i l
  combine (lines k f i l) (flat n) = lines k f i (l + n)
  combine (lines k f i l) (lines k′ f′ i′ l′) =
    lines (k + suc k′) f (i + (rows-of (l + f′) + i′)) l′

  unit : Bool → Summary
  unit true = lines 0 0 0 0
  unit false = flat 1

  -- The summary of a text, unit by unit.
  summary : List ℕ → Summary
  summary [] = flat 0
  summary (x ∷ xs) = combine (unit (is-break x)) (summary xs)

  -- The rows the whole text takes.
  total : Summary → ℕ
  total (flat n) = rows-of n
  total (lines k f i l) = rows-of f + (i + rows-of l)

  -- The rows of a text, scanning its lines: n units of the current line
  -- are already counted.
  scan : ℕ → List ℕ → ℕ
  scan-step : Bool → ℕ → List ℕ → ℕ

  scan n [] = rows-of n
  scan n (x ∷ xs) = scan-step (is-break x) n xs

  scan-step true n xs = rows-of n + scan 0 xs
  scan-step false n xs = scan (suc n) xs

  ----------------------------------------------------------------------
  -- A monoid

  combine-identityˡ : ∀ s → combine (flat 0) s ≡ s
  combine-identityˡ (flat n) = refl
  combine-identityˡ (lines k f i l) = refl

  combine-identityʳ : ∀ s → combine s (flat 0) ≡ s
  combine-identityʳ (flat n) = cong flat (+-identityʳ n)
  combine-identityʳ (lines k f i l) = cong (lines k f i) (+-identityʳ l)

  private
    -- Regroup the rows of a middle summary.
    regroup : ∀ a b c d e → (a + (b + c)) + (d + e) ≡ a + (b + (c + (d + e)))
    regroup a b c d e =
      +-assoc a (b + c) (d + e) ∙ cong (a +_) (+-assoc b c (d + e))

    breaks : ∀ k k′ k″ → (k + suc k′) + suc k″ ≡ k + suc (k′ + suc k″)
    breaks k k′ k″ = +-assoc k (suc k′) (suc k″)

  combine-assoc : ∀ a b c → combine (combine a b) c ≡ combine a (combine b c)
  combine-assoc (flat m) (flat n) (flat o) = cong flat (+-assoc m n o)
  combine-assoc (flat m) (flat n) (lines k f i l) = cong (λ x → lines k x i l) (+-assoc m n f)
  combine-assoc (flat m) (lines k f i l) (flat o) = refl
  combine-assoc (flat m) (lines k f i l) (lines k′ f′ i′ l′) = refl
  combine-assoc (lines k f i l) (flat n) (flat o) = cong (lines k f i) (+-assoc l n o)
  combine-assoc (lines k f i l) (flat n) (lines k′ f′ i′ l′) =
    cong (λ x → lines (k + suc k′) f (i + (rows-of x + i′)) l′) (+-assoc l n f′)
  combine-assoc (lines k f i l) (lines k′ f′ i′ l′) (flat o) = refl
  combine-assoc (lines k f i l) (lines k′ f′ i′ l′) (lines k″ f″ i″ l″) =
    cong₂ (λ x y → lines x f y l″) (breaks k k′ k″)
      (regroup i (rows-of (l + f′)) i′ (rows-of (l′ + f″)) i″)

  ----------------------------------------------------------------------
  -- The summary of a concatenation combines the summaries of its parts

  summary-++ : ∀ xs ys → summary (xs ++ ys) ≡ combine (summary xs) (summary ys)
  summary-++ [] ys = sym (combine-identityˡ (summary ys))
  summary-++ (x ∷ xs) ys =
    cong (combine (unit (is-break x))) (summary-++ xs ys)
    ∙ sym (combine-assoc (unit (is-break x)) (summary xs) (summary ys))

  ----------------------------------------------------------------------
  -- The summary counts the rows that scanning the lines counts

  private
    after-break : ∀ n s → total (combine (lines 0 (n + 0) 0 0) s) ≡ rows-of n + total s
    after-break n (flat m) rewrite +-identityʳ n = refl
    after-break n (lines k f i l) rewrite +-identityʳ n =
      cong (rows-of n +_) (+-assoc (rows-of f) i (rows-of l))

  scan-total : ∀ n xs → scan n xs ≡ total (combine (flat n) (summary xs))
  scan-total n [] = cong rows-of (sym (+-identityʳ n))
  scan-total n (x ∷ xs) = step (is-break x)
    where
    step : ∀ b → scan-step b n xs ≡ total (combine (flat n) (combine (unit b) (summary xs)))
    step false =
      scan-total (suc n) xs
      ∙ cong (λ m → total (combine (flat m) (summary xs))) (sym (+-suc n 0 ∙ cong suc (+-identityʳ n)))
      ∙ cong total (combine-assoc (flat n) (flat 1) (summary xs))
    step true =
      cong (rows-of n +_) (scan-total 0 xs ∙ cong total (combine-identityˡ (summary xs)))
      ∙ sym (after-break n (summary xs))
      ∙ cong total (combine-assoc (flat n) (lines 0 0 0 0) (summary xs))

  -- The rows of a text, from its summary.
  rows-correct : ∀ xs → total (summary xs) ≡ scan 0 xs
  rows-correct xs = sym (scan-total 0 xs ∙ cong total (combine-identityˡ (summary xs)))
