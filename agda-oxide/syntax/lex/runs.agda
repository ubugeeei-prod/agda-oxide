{-# OPTIONS --safe --without-K #-}

module runs where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ; _<_ to _<ᵇ_)
open import tokens using (sym; trans; cong; ==-true)

-- The byte classes of `flags`, for ASCII codes. `Utf8.is_space` holds for
-- 9 .. 13 and 32 among them; `control` for the other codes below 32 and
-- for 127; `special` for . ; { } ( ) @ ".
module Classes where

  or and : Bool → Bool → Bool
  or true b = true
  or false b = b
  and true b = b
  and false b = false

  not : Bool → Bool
  not true = false
  not false = true

  ascii-space : ℕ → Bool
  ascii-space c = or (and (8 <ᵇ c) (c <ᵇ 14)) (c == 32)

  control : ℕ → Bool
  control c = or (and (c <ᵇ 32) (not (ascii-space c))) (c == 127)

  special : ℕ → Bool
  special c =
    or (c == 46) (or (c == 59) (or (c == 123) (or (c == 125)
      (or (c == 40) (or (c == 41) (or (c == 64) (c == 34)))))))

  word : ℕ → Bool
  word c = and (c <ᵇ 128) (and (not (control c)) (and (not (ascii-space c)) (not (special c))))

  space-flag : ℕ → Bool
  space-flag c = and (c <ᵇ 128) (and (ascii-space c) (and (not (c == 10)) (not (c == 13))))

  plain : ℕ → Bool
  plain c = and (c <ᵇ 128) (and (not (c == 9)) (and (not (c == 10)) (not (c == 13))))

  -- The bytes with a one-byte branch of their own in `scan_ascii`.
  bumps : ℕ → Bool
  bumps c = or (c == 40) (or (c == 41) (or (c == 123) (or (c == 125) (or (c == 46) (or (c == 59) (c == 64))))))

  -- The ASCII bytes that reach the last branch of `scan_ascii`: not a blank
  -- or space-flagged byte, not a line end, not a control byte, not a byte
  -- with a branch of its own, and not a quote.
  reaches-word : ℕ → Bool
  reaches-word c =
    and (c <ᵇ 128) (and (not (or (c == 32) (space-flag c)))
      (and (not (c == 10)) (and (not (c == 13)) (and (not (control c))
        (and (not (bumps c)) (and (not (c == 34)) (not (c == 39))))))))

  implies : Bool → Bool → Bool
  implies true b = b
  implies false b = true

  every-below : (ℕ → Bool) → ℕ → Bool
  every-below p zero = true
  every-below p (suc k) = and (p k) (every-below p k)

  -- Every such byte has `word_flag`, so `scan_word` takes at least it.
  last-branch-is-word : every-below (λ c → implies (reaches-word c) (word c)) 128 ≡ true
  last-branch-is-word = refl

  and-left : ∀ a b → and a b ≡ true → a ≡ true
  and-left true b p = refl

  and-right : ∀ a b → and a b ≡ true → b ≡ true
  and-right true b p = p

  every-sound : ∀ p k c → every-below p k ≡ true → (c <ᵇ k) ≡ true → p c ≡ true
  every-sound p (suc k) c all lt = by (c == k) refl
    where
    by : ∀ b → (c == k) ≡ b → p c ≡ true
    by true eq = trans (cong p (==-true c k eq)) (and-left (p k) _ all)
    by false eq = every-sound p k c (and-right (p k) _ all) (below c k lt eq)
      where
      below : ∀ c k → (c <ᵇ suc k) ≡ true → (c == k) ≡ false → (c <ᵇ k) ≡ true
      below zero zero lt ()
      below zero (suc k) lt eq = refl
      below (suc c) (suc k) lt eq = below c k lt eq

  reaches-word-is-word : ∀ c → reaches-word c ≡ true → word c ≡ true
  reaches-word-is-word c reach =
    implied (every-sound (λ c → implies (reaches-word c) (word c)) 128 c last-branch-is-word
      (and-left (c <ᵇ 128) _ reach))
    where
    implied : implies (reaches-word c) (word c) ≡ true → word c ≡ true
    implied p = trans (sym (cong (λ b → implies b (word c)) reach)) p
