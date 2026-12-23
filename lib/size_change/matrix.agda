{-# OPTIONS --safe --without-K #-}

module matrix where

open import Agda.Builtin.Nat
  using (zero; suc; _+_; _*_; div-helper; mod-helper) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import order using (cong; trans; sym; +-suc; +-zero; +-comm)

-- A sparse row packs a column and a code as `(column lsl 16) lor code`,
-- read back with `lsr 16` and `land 0xffff`. The model reads these as
-- `column * 65536 + code`, division, and remainder, on a code below 65536;
-- the conformance test checks the round trip on a wide row. It does not
-- model OCaml's operators as bit operations.
infix 4 _≤ᴺ_
data _≤ᴺ_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ᴺ n
  s≤s : ∀ {m n} → m ≤ᴺ n → suc m ≤ᴺ suc n

-- Prove the arithmetic for a symbolic radix. Splitting a column while
-- the radix is concrete would expand the large numeral into successors.
pack-with : ℕ → ℕ → ℕ → ℕ
pack-with m column code = column * suc m + code

pack : ℕ → ℕ → ℕ
pack = pack-with 65535

column-of code-of : ℕ → ℕ
column-of entry = div-helper 0 65535 entry 65535
code-of entry = mod-helper 0 65535 entry 65535

-- Agda's `div-helper` and `mod-helper` before and after a full step.
div-short : ∀ k m n j → n ≤ᴺ j → div-helper k m n j ≡ k
div-short k m zero j below = refl
div-short k m (suc n) (suc j) (s≤s below) = div-short k m n j below

div-step : ∀ k m j n → div-helper k m (suc (j + n)) j ≡ div-helper (suc k) m n m
div-step k m zero n = refl
div-step k m (suc j) n = div-step k m j n

mod-short : ∀ k m n j → n ≤ᴺ j → mod-helper k m n j ≡ k + n
mod-short k m zero j below = sym (+-zero k)
mod-short k m (suc n) (suc j) (s≤s below) =
  trans (mod-short (suc k) m n j below) (sym (+-suc k n))

mod-step : ∀ k m j n → mod-helper k m (suc (j + n)) j ≡ mod-helper 0 m n m
mod-step k m zero n = refl
mod-step k m (suc j) n = mod-step (suc k) m j n

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

column-acc : ∀ m q column code → code ≤ᴺ m →
  div-helper q m (pack-with m column code) m ≡ q + column
column-acc m q zero code below =
  trans (div-short q m code m below) (sym (+-zero q))
column-acc m q (suc column) code below =
  trans (cong (λ n → div-helper q m n m)
           (+-assoc (suc m) (column * suc m) code))
    (trans (div-step q m m (pack-with m column code))
      (trans (column-acc m (suc q) column code below) (sym (+-suc q column))))

-- `entry lsr 16` reads back the column …
column-pack : ∀ column code → code ≤ᴺ 65535 →
  column-of (pack column code) ≡ column
column-pack column code below = column-acc 65535 0 column code below

-- … and `entry land 0xffff` the code.
code-acc : ∀ m column code → code ≤ᴺ m →
  mod-helper 0 m (pack-with m column code) m ≡ code
code-acc m zero code below = mod-short 0 m code m below
code-acc m (suc column) code below =
  trans (cong (λ n → mod-helper 0 m n m)
           (+-assoc (suc m) (column * suc m) code))
    (trans (mod-step 0 m m (pack-with m column code))
      (code-acc m column code below))

code-pack : ∀ column code → code ≤ᴺ 65535 → code-of (pack column code) ≡ code
code-pack column code below = code-acc 65535 column code below

-- Packing keeps columns in order, so the packed row stays sorted for the
-- binary search of `get`.
+-mono : ∀ a {m n} → m ≤ᴺ n → a + m ≤ᴺ a + n
+-mono zero p = p
+-mono (suc a) p = s≤s (+-mono a p)

subst-≤ˡ : ∀ {a b c} → a ≡ b → a ≤ᴺ c → b ≤ᴺ c
subst-≤ˡ refl p = p

subst-≤ʳ : ∀ {a b c} → b ≡ c → a ≤ᴺ b → a ≤ᴺ c
subst-≤ʳ refl p = p

-- A code within the radix stays below the next column's first entry.
pack-below : ∀ m column code → code ≤ᴺ m →
  suc (pack-with m column code) ≤ᴺ pack-with m (suc column) 0
pack-below m column code below =
  subst-≤ˡ (+-suc (column * suc m) code)
    (subst-≤ʳ
       (trans (+-comm (column * suc m) (suc m))
          (sym (+-zero (suc m + column * suc m))))
       (+-mono (column * suc m) (s≤s below)))
