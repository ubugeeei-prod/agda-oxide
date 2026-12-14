{-# OPTIONS --safe --without-K #-}

module logged_command where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each command takes the next log number, so no two commands of one process
-- share a log, and a command's output is returned only for the expected
-- exit status.

data _≢_ : Nat → Nat → Set where
  zero-suc : ∀ {n} → zero ≢ suc n
  suc-zero : ∀ {n} → suc n ≢ zero
  suc-suc : ∀ {m n} → m ≢ n → suc m ≢ suc n

-- A command at log number n and any later command, at n + suc k, use
-- different logs.
later-differs : ∀ n k → n ≢ (n + suc k)
later-differs zero k = zero-suc
later-differs (suc n) k = suc-suc (later-differs n k)

data Result : Set where
  output failure : Result

equal : Nat → Nat → Bool
equal zero zero = true
equal zero (suc _) = false
equal (suc _) zero = false
equal (suc m) (suc n) = equal m n

select : Bool → Result
select true = output
select false = failure

checked : Nat → Nat → Result
checked expected status = select (equal expected status)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

reflexive : ∀ n → equal n n ≡ true
reflexive zero = refl
reflexive (suc n) = reflexive n

-- A command that exits with the expected status yields its output ...
expected-output : ∀ n → checked n n ≡ output
expected-output n = cong select (reflexive n)

-- ... and any other status fails.
other-fails : ∀ expected status → equal expected status ≡ false →
  checked expected status ≡ failure
other-fails expected status p = cong select p

-- The model abstracts logs to their numbers and statuses to naturals.
-- Spawning processes and writing the files are covered by the executable
-- cases.
