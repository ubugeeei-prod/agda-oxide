{-# OPTIONS --safe --without-K #-}

module agda_scan where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)

open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_; _-_ to _∸_)

open import tokens using
  (sym; trans; cong; _≤_; z≤n; s≤s; m≤n⇒m≤1+n;
   ==-true; ≤-trans; ≤-refl; ≤-+ʳ; _×′_; _,′_;
   Tiles; module Loop)
open import runs using (module Classes)

-- The branches over positions. `byte p` reads the source; `decode-width`,
-- `valid`, `unicode-space` and `literal-space` are what `Utf8.decode`
-- reports at a position, with the contract that `utf8.agda` proves: every
-- decode below the end consumes at least one byte and never passes the end.
-- `lambda-before` is the test of `lambda_before`. Each loop takes the source
-- length as fuel; every iteration that continues moves at least one byte.
-- The primitives check the end themselves; in `agda_scan.ml` their callers have
-- checked it.
module Branches (n : ℕ) (byte decode-width : ℕ → ℕ)
                (valid unicode-space literal-space lambda-before : ℕ → Bool)
                (width-progress : ∀ p → suc p ≤ n → 1 ≤ decode-width p)
                (width-within : ∀ p → suc p ≤ n → p + decode-width p ≤ n) where

  open Classes using (and; or; not; word; space-flag; plain; control; bumps; reaches-word;
                      reaches-word-is-word; and-left; and-right)

  choose : Bool → ℕ → ℕ → ℕ
  choose true x y = x
  choose false x y = y

  -- `advance`: one decoded scalar, or CRLF as one step when the LF is there.
  crlf : ℕ → Bool
  crlf p = and (byte p == 13) (and (suc p <ᵇ n) (byte (suc p) == 10))

  advance : ℕ → ℕ
  advance p = choose (p <ᵇ n) (p + choose (crlf p) 2 (decode-width p)) p

  -- `bump` and the plain runs of `skip_plain`, `scan_space` and `scan_word`,
  -- one byte at a time; `text_scan` proves the word-at-a-time skip equal.
  bump : ℕ → ℕ
  bump p = choose (p <ᵇ n) (suc p) p

  skip-while : ℕ → (ℕ → Bool) → ℕ → ℕ
  skip-while zero t p = p
  skip-while (suc f) t p = choose (and (p <ᵇ n) (t (byte p))) (skip-while f t (suc p)) p

  -- A loop that skips a run, then either stops or takes one more step.
  cycle : ℕ → (ℕ → ℕ) → (ℕ → Bool) → (ℕ → ℕ) → ℕ → ℕ
  cycle zero pre c b p = p
  cycle (suc f) pre c b p = choose (c (pre p)) (cycle f pre c b (b (pre p))) (pre p)

  plain-not : ℕ → ℕ → ℕ → Bool
  plain-not first second b = and (plain b) (and (not (b == first)) (not (b == second)))

  scan-space : ℕ → ℕ
  scan-space = cycle n (skip-while n (λ b → b == 32))
    (λ q → and (q <ᵇ n) (or (space-flag (byte q)) (and (127 <ᵇ byte q) (unicode-space q))))
    advance

  word-step : ℕ → ℕ
  word-step q = choose (q <ᵇ n) (q + decode-width q) q

  scan-word : ℕ → ℕ
  scan-word = cycle n (skip-while n word)
    (λ q → and (q <ᵇ n) (and (127 <ᵇ byte q) (and (valid q) (not (unicode-space q)))))
    word-step

  scan-line-comment : ℕ → ℕ
  scan-line-comment = cycle n (skip-while n (plain-not 10 10))
    (λ q → and (q <ᵇ n) (not (or (byte q == 10) (byte q == 13))))
    advance

  starts : ℕ → ℕ → ℕ → Bool
  starts a b q = and (suc q <ᵇ n) (and (byte q == a) (byte (suc q) == b))

  -- `scan_nested`: the depth decides whether the loop goes on.
  nested-loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  nested-loop o₁ o₂ c₁ c₂ zero d p = p
  nested-loop o₁ o₂ c₁ c₂ (suc f) zero p = p
  nested-loop o₁ o₂ c₁ c₂ (suc f) (suc d) p =
    choose (skip-while n (plain-not o₁ c₁) p <ᵇ n)
      (choose (starts o₁ o₂ (skip-while n (plain-not o₁ c₁) p))
        (nested-loop o₁ o₂ c₁ c₂ f (suc (suc d)) (advance (advance (skip-while n (plain-not o₁ c₁) p))))
        (choose (starts c₁ c₂ (skip-while n (plain-not o₁ c₁) p))
          (nested-loop o₁ o₂ c₁ c₂ f d (advance (advance (skip-while n (plain-not o₁ c₁) p))))
          (nested-loop o₁ o₂ c₁ c₂ f (suc d) (advance (skip-while n (plain-not o₁ c₁) p)))))
      (skip-while n (plain-not o₁ c₁) p)

  scan-nested : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  scan-nested o₁ o₂ c₁ c₂ p = nested-loop o₁ o₂ c₁ c₂ n 1 (advance (advance p))

  -- `scan_quoted`: an escape may be followed by a gap of spaces.
  space-at : ℕ → Bool
  space-at q = and (q <ᵇ n) (literal-space q)

  spaces : ℕ → ℕ → ℕ
  spaces zero q = q
  spaces (suc f) q = choose (space-at q) (spaces f (advance q)) q

  gap-end : ℕ → ℕ
  gap-end r = choose (and (r <ᵇ n) (byte r == 92)) (advance r) r

  mutual
    quoted-loop : ℕ → ℕ → ℕ → ℕ
    quoted-loop delimiter zero p = p
    quoted-loop delimiter (suc f) p =
      choose (skip-while n (plain-not delimiter 92) p <ᵇ n)
        (after-byte delimiter f (byte (skip-while n (plain-not delimiter 92) p))
          (advance (skip-while n (plain-not delimiter 92) p)))
        (skip-while n (plain-not delimiter 92) p)

    after-byte : ℕ → ℕ → ℕ → ℕ → ℕ
    after-byte delimiter f b q =
      choose (b == delimiter) q
        (choose (and (b == 92) (q <ᵇ n))
          (choose (space-at q) (quoted-loop delimiter f (gap-end (spaces n q)))
            (quoted-loop delimiter f (advance q)))
          (quoted-loop delimiter f q))

  scan-quoted : ℕ → ℕ → ℕ
  scan-quoted delimiter p = quoted-loop delimiter n (advance p)

  -- `scan_ascii`, by its first byte and the byte after it.
  next-byte : ℕ → ℕ
  next-byte p = choose (suc p <ᵇ n) (byte (suc p)) 0

  scan-ascii : ℕ → ℕ
  scan-ascii p =
    choose (and (byte p == 45) (next-byte p == 45)) (scan-line-comment p)
    (choose (and (byte p == 123) (next-byte p == 45)) (scan-nested 123 45 45 125 p)
    (choose (and (byte p == 123) (next-byte p == 33)) (scan-nested 123 33 33 125 p)
    (choose (bumps (byte p)) (bump p)
    (choose (byte p == 34) (scan-quoted 34 p)
    (choose (byte p == 39) (scan-quoted 39 p)
    (choose (and (byte p == 92) (lambda-before (suc p))) (bump p)
    (scan-word p)))))))

  bom : Bool
  bom = and (2 <ᵇ n) (and (byte 0 == 239) (and (byte 1 == 187) (byte 2 == 191)))

  -- `scan_one`, by the first byte.
  scan-one : ℕ → ℕ
  scan-one p =
    choose (byte p <ᵇ 128)
      (choose (or (byte p == 32) (space-flag (byte p))) (scan-space p)
      (choose (byte p == 10) (suc p)
      (choose (byte p == 13) (advance p)
      (choose (control (byte p)) (advance p)
      (scan-ascii p)))))
      (choose (and (p == 0) bom) 3
      (choose (not (valid p)) (advance p)
      (choose (unicode-space p) (scan-space p)
      (scan-word p))))

  ----------------------------------------------------------------------
  -- Every branch stays within the source and moves forward

  Within : ℕ → ℕ → Set
  Within p q = (p ≤ q) ×′ (q ≤ n)

  Mono : (ℕ → ℕ) → Set
  Mono f = ∀ p → p ≤ n → Within p (f p)

  within-trans : ∀ {p q r} → Within p q → Within q r → Within p r
  within-trans (pq ,′ qn) (qr ,′ rn) = ≤-trans pq qr ,′ rn

  stay : ∀ p → p ≤ n → Within p p
  stay p le = ≤-refl p ,′ le

  by-choice : ∀ (R : ℕ → Set) b {x y} → (b ≡ true → R x) → (b ≡ false → R y) → R (choose b x y)
  by-choice R true t f = t refl
  by-choice R false t f = f refl

  <ᵇ-true : ∀ m k → (m <ᵇ k) ≡ true → suc m ≤ k
  <ᵇ-true zero (suc k) p = s≤s z≤n
  <ᵇ-true (suc m) (suc k) p = s≤s (<ᵇ-true m k p)

  <ᵇ-of : ∀ {m k} → suc m ≤ k → (m <ᵇ k) ≡ true
  <ᵇ-of {zero} {suc k} (s≤s z≤n) = refl
  <ᵇ-of {suc m} {suc k} (s≤s le) = <ᵇ-of le

  ≤-step′ : ∀ {m k} → suc m ≤ k → m ≤ k
  ≤-step′ {zero} le = z≤n
  ≤-step′ {suc m} (s≤s le) = s≤s (≤-step′ le)

  ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
  ≡-≤ {a} refl = ≤-refl a

  plus-two : ∀ p → suc (suc p) ≡ p + 2
  plus-two zero = refl
  plus-two (suc p) = cong suc (plus-two p)

  advance-mono : Mono advance
  advance-mono p le = by-choice (Within p) (p <ᵇ n)
    (λ below → by-choice (λ w → Within p (p + w)) (crlf p)
      (λ pair → ≤-+ʳ p 2 ,′ ≤-trans (≡-≤ (sym (plus-two p)))
        (<ᵇ-true (suc p) n (and-left _ _ (and-right (byte p == 13) _ pair))))
      (λ single → ≤-+ʳ p (decode-width p) ,′ width-within p (<ᵇ-true p n below)))
    (λ above → stay p le)

  advance-progress : ∀ p → suc p ≤ n → suc p ≤ advance p
  advance-progress p lt = by-choice (λ q → suc p ≤ q) (p <ᵇ n)
    (λ below → by-choice (λ w → suc p ≤ p + w) (crlf p)
      (λ pair → ≤-trans (≤-step′ (s≤s (s≤s (≤-refl p)))) (≡-≤ (plus-two p)))
      (λ single → ≤-trans (≡-≤ (sym (+-one p))) (+-mono-one p (width-progress p lt))))
    (λ above → ⊥-absurd (trans (sym (<ᵇ-of lt)) above))
    where
    +-one : ∀ m → m + 1 ≡ suc m
    +-one zero = refl
    +-one (suc m) = cong suc (+-one m)
    +-mono-one : ∀ m {w} → 1 ≤ w → m + 1 ≤ m + w
    +-mono-one zero le = le
    +-mono-one (suc m) le = s≤s (+-mono-one m le)
    ⊥-absurd : ∀ {A : Set} → true ≡ false → A
    ⊥-absurd ()

  bump-mono : Mono bump
  bump-mono p le = by-choice (Within p) (p <ᵇ n)
    (λ below → m≤n⇒m≤1+n (≤-refl p) ,′ <ᵇ-true p n below) (λ above → stay p le)

  bump-progress : ∀ p → suc p ≤ n → suc p ≤ bump p
  bump-progress p lt = by-choice (λ q → suc p ≤ q) (p <ᵇ n) (λ _ → ≤-refl (suc p))
    (λ above → absurd (trans (sym (<ᵇ-of lt)) above))
    where
    absurd : ∀ {A : Set} → true ≡ false → A
    absurd ()

  skip-mono : ∀ f t → Mono (skip-while f t)
  skip-mono zero t p le = stay p le
  skip-mono (suc f) t p le = by-choice (Within p) (and (p <ᵇ n) (t (byte p)))
    (λ go → within-trans (m≤n⇒m≤1+n (≤-refl p) ,′ <ᵇ-true p n (and-left _ _ go))
      (skip-mono f t (suc p) (<ᵇ-true p n (and-left _ _ go))))
    (λ _ → stay p le)

  skip-progress : ∀ f t p → suc p ≤ n → t (byte p) ≡ true → suc p ≤ skip-while (suc f) t p
  skip-progress f t p lt yes =
    trans-≤ (cong (λ b → choose b (skip-while f t (suc p)) p) both)
      (Σ-fst (skip-mono f t (suc p) lt))
    where
    both : and (p <ᵇ n) (t (byte p)) ≡ true
    both = trans (cong (λ b → and b (t (byte p))) (<ᵇ-of lt)) yes
    Σ-fst : ∀ {A B : Set} → A ×′ B → A
    Σ-fst (a ,′ b) = a
    trans-≤ : ∀ {x} → x ≡ skip-while f t (suc p) → suc p ≤ skip-while f t (suc p) → suc p ≤ x
    trans-≤ refl le = le

  skip-stops : ∀ f t p → t (byte p) ≡ false → skip-while (suc f) t p ≡ p
  skip-stops f t p no =
    cong (λ b → choose b (skip-while f t (suc p)) p) (and-false (p <ᵇ n) no)
    where
    and-false : ∀ a {b} → b ≡ false → and a b ≡ false
    and-false true eq = eq
    and-false false eq = refl

  cycle-mono : ∀ f pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    Mono (cycle f pre c b)
  cycle-mono zero pre c b mp mb p le = stay p le
  cycle-mono (suc f) pre c b mp mb p le = by-choice (Within p) (c (pre p))
    (λ go → within-trans (mp p le)
      (within-trans (mb (pre p) (Σ-snd (mp p le)) go)
        (cycle-mono f pre c b mp mb (b (pre p)) (Σ-snd (mb (pre p) (Σ-snd (mp p le)) go)))))
    (λ _ → mp p le)
    where
    Σ-snd : ∀ {A B : Set} → A ×′ B → B
    Σ-snd (a ,′ b) = b

  -- What a cycle reaches: at least its first run, and at least its first
  -- step when the run is followed by one.
  cycle-pre : ∀ f pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → p ≤ n → pre p ≤ cycle (suc f) pre c b p
  cycle-pre f pre c b mp mb p le = by-choice (λ r → pre p ≤ r) (c (pre p))
    (λ go → ≤-trans (fst (mb (pre p) (snd (mp p le)) go))
      (fst (cycle-mono f pre c b mp mb (b (pre p)) (snd (mb (pre p) (snd (mp p le)) go)))))
    (λ _ → ≤-refl (pre p))
    where
    fst : ∀ {A B : Set} → A ×′ B → A
    fst (a ,′ x) = a
    snd : ∀ {A B : Set} → A ×′ B → B
    snd (a ,′ x) = x

  cycle-step : ∀ f pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → p ≤ n → c (pre p) ≡ true → b (pre p) ≤ cycle (suc f) pre c b p
  cycle-step f pre c b mp mb p le go =
    trans-≤ (cong (λ x → choose x (cycle f pre c b (b (pre p))) (pre p)) go)
      (fst (cycle-mono f pre c b mp mb (b (pre p)) (snd (mb (pre p) (snd (mp p le)) go))))
    where
    fst : ∀ {A B : Set} → A ×′ B → A
    fst (a ,′ x) = a
    snd : ∀ {A B : Set} → A ×′ B → B
    snd (a ,′ x) = x
    trans-≤ : ∀ {x} → x ≡ cycle f pre c b (b (pre p)) → b (pre p) ≤ cycle f pre c b (b (pre p)) → b (pre p) ≤ x
    trans-≤ refl le′ = le′

  fst′ : ∀ {A B : Set} → A ×′ B → A
  fst′ (a ,′ b) = a

  snd′ : ∀ {A B : Set} → A ×′ B → B
  snd′ (a ,′ b) = b

  word-step-mono : Mono word-step
  word-step-mono q le = by-choice (Within q) (q <ᵇ n)
    (λ below → ≤-+ʳ q (decode-width q) ,′ width-within q (<ᵇ-true q n below))
    (λ _ → stay q le)

  scan-space-mono : Mono scan-space
  scan-space-mono = cycle-mono n _ _ advance (skip-mono n _) (λ q le _ → advance-mono q le)

  scan-word-mono : Mono scan-word
  scan-word-mono = cycle-mono n _ _ word-step (skip-mono n _) (λ q le _ → word-step-mono q le)

  scan-line-comment-mono : Mono scan-line-comment
  scan-line-comment-mono = cycle-mono n _ _ advance (skip-mono n _) (λ q le _ → advance-mono q le)

  twice : Mono (λ q → advance (advance q))
  twice q le = within-trans (advance-mono q le) (advance-mono (advance q) (snd′ (advance-mono q le)))

  nested-mono : ∀ o₁ o₂ c₁ c₂ f d → Mono (nested-loop o₁ o₂ c₁ c₂ f d)
  nested-mono o₁ o₂ c₁ c₂ zero d p le = stay p le
  nested-mono o₁ o₂ c₁ c₂ (suc f) zero p le = stay p le
  nested-mono o₁ o₂ c₁ c₂ (suc f) (suc d) p le =
    within-trans (skip-mono n (plain-not o₁ c₁) p le)
      (by-choice (Within q) (q <ᵇ n)
        (λ _ → by-choice (Within q) (starts o₁ o₂ q)
          (λ _ → within-trans (twice q qn) (nested-mono o₁ o₂ c₁ c₂ f (suc (suc d)) _ (snd′ (twice q qn))))
          (λ _ → by-choice (Within q) (starts c₁ c₂ q)
            (λ _ → within-trans (twice q qn) (nested-mono o₁ o₂ c₁ c₂ f d _ (snd′ (twice q qn))))
            (λ _ → within-trans (advance-mono q qn)
              (nested-mono o₁ o₂ c₁ c₂ f (suc d) _ (snd′ (advance-mono q qn))))))
        (λ _ → stay q qn))
    where
    q = skip-while n (plain-not o₁ c₁) p
    qn = snd′ (skip-mono n (plain-not o₁ c₁) p le)

  scan-nested-mono : ∀ o₁ o₂ c₁ c₂ → Mono (scan-nested o₁ o₂ c₁ c₂)
  scan-nested-mono o₁ o₂ c₁ c₂ p le =
    within-trans (twice p le) (nested-mono o₁ o₂ c₁ c₂ n 1 _ (snd′ (twice p le)))

  spaces-mono : ∀ f → Mono (spaces f)
  spaces-mono zero q le = stay q le
  spaces-mono (suc f) q le = by-choice (Within q) (space-at q)
    (λ _ → within-trans (advance-mono q le) (spaces-mono f _ (snd′ (advance-mono q le))))
    (λ _ → stay q le)

  gap-end-mono : Mono gap-end
  gap-end-mono r le = by-choice (Within r) (and (r <ᵇ n) (byte r == 92))
    (λ _ → advance-mono r le) (λ _ → stay r le)

  mutual
    quoted-mono : ∀ d f → Mono (quoted-loop d f)
    quoted-mono d zero p le = stay p le
    quoted-mono d (suc f) p le =
      within-trans (skip-mono n (plain-not d 92) p le)
        (by-choice (Within q) (q <ᵇ n)
          (λ _ → within-trans (advance-mono q qn)
            (after-mono d f (byte q) (advance q) (snd′ (advance-mono q qn))))
          (λ _ → stay q qn))
      where
      q = skip-while n (plain-not d 92) p
      qn = snd′ (skip-mono n (plain-not d 92) p le)

    after-mono : ∀ d f b q → q ≤ n → Within q (after-byte d f b q)
    after-mono d f b q le = by-choice (Within q) (b == d) (λ _ → stay q le)
      (λ _ → by-choice (Within q) (and (b == 92) (q <ᵇ n))
        (λ _ → by-choice (Within q) (space-at q)
          (λ _ → within-trans (spaces-mono n q le)
            (within-trans (gap-end-mono _ (snd′ (spaces-mono n q le)))
              (quoted-mono d f _ (snd′ (gap-end-mono _ (snd′ (spaces-mono n q le)))))))
          (λ _ → within-trans (advance-mono q le) (quoted-mono d f _ (snd′ (advance-mono q le)))))
        (λ _ → quoted-mono d f q le))

  scan-quoted-mono : ∀ d → Mono (scan-quoted d)
  scan-quoted-mono d p le =
    within-trans (advance-mono p le) (quoted-mono d n _ (snd′ (advance-mono p le)))

  scan-ascii-mono : Mono scan-ascii
  scan-ascii-mono p le =
    by-choice (Within p) (and (byte p == 45) (next-byte p == 45)) (λ _ → scan-line-comment-mono p le) λ _ →
    by-choice (Within p) (and (byte p == 123) (next-byte p == 45)) (λ _ → scan-nested-mono 123 45 45 125 p le) λ _ →
    by-choice (Within p) (and (byte p == 123) (next-byte p == 33)) (λ _ → scan-nested-mono 123 33 33 125 p le) λ _ →
    by-choice (Within p) (bumps (byte p)) (λ _ → bump-mono p le) λ _ →
    by-choice (Within p) (byte p == 34) (λ _ → scan-quoted-mono 34 p le) λ _ →
    by-choice (Within p) (byte p == 39) (λ _ → scan-quoted-mono 39 p le) λ _ →
    by-choice (Within p) (and (byte p == 92) (lambda-before (suc p))) (λ _ → bump-mono p le) λ _ →
    scan-word-mono p le

  -- Below the end the source length is a successor, so every loop runs.
  data Successor : Set where
    successor : ∀ m → n ≡ suc m → Successor

  successor-of : ∀ {p} → suc p ≤ n → Successor
  successor-of {p} lt = by n refl lt
    where
    by : ∀ k → n ≡ k → suc p ≤ k → Successor
    by (suc m) eq le = successor m eq

  at-fuel : ∀ {p} (F : ℕ → Set) → suc p ≤ n → (∀ m → F (suc m)) → F n
  at-fuel {p} F lt all = go (successor-of lt)
    where
    go : Successor → F n
    go (successor m eq) = subst′ (sym eq) (all m)
      where
      subst′ : ∀ {a c} → a ≡ c → F a → F c
      subst′ refl x = x

  skip-stops-any : ∀ f t p → t (byte p) ≡ false → skip-while f t p ≡ p
  skip-stops-any zero t p no = refl
  skip-stops-any (suc f) t p no = skip-stops f t p no

  skip-moves : ∀ t p → suc p ≤ n → t (byte p) ≡ true → suc p ≤ skip-while n t p
  skip-moves t p lt yes = at-fuel (λ f → suc p ≤ skip-while f t p) lt
    (λ m → skip-progress m t p lt yes)

  cycle-run : ∀ pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → suc p ≤ n → pre p ≤ cycle n pre c b p
  cycle-run pre c b mp mb p lt = at-fuel (λ f → pre p ≤ cycle f pre c b p) lt
    (λ m → cycle-pre m pre c b mp mb p (≤-step′ lt))

  cycle-steps : ∀ pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → suc p ≤ n → c (pre p) ≡ true → b (pre p) ≤ cycle n pre c b p
  cycle-steps pre c b mp mb p lt go = at-fuel (λ f → b (pre p) ≤ cycle f pre c b p) lt
    (λ m → cycle-step m pre c b mp mb p (≤-step′ lt) go)

  -- Facts about a byte from 128 and about the conditions of the branches.
  not-true : ∀ {b} → b ≡ false → not b ≡ true
  not-true refl = refl

  and-true : ∀ {a b} → a ≡ true → b ≡ true → and a b ≡ true
  and-true refl refl = refl

  or-left : ∀ {a} b → a ≡ true → or a b ≡ true
  or-left b refl = refl

  or-right : ∀ a {b} → a ≡ false → b ≡ true → or a b ≡ true
  or-right false refl refl = refl

  ==-other : ∀ {c} k → suc k ≤ c → (c == k) ≡ false
  ==-other {suc c} zero le = refl
  ==-other {suc c} (suc k) (s≤s le) = ==-other k le

  high-byte : ∀ c → (c <ᵇ 128) ≡ false → 128 ≤ c
  high-byte c no = from c 128 no
    where
    from : ∀ c k → (c <ᵇ k) ≡ false → k ≤ c
    from c zero p = z≤n
    from zero (suc k) ()
    from (suc c) (suc k) p = s≤s (from c k p)

  high-not-word : ∀ c → (c <ᵇ 128) ≡ false → word c ≡ false
  high-not-word c no =
    cong (λ b → and b (and (not (control c)) (and (not (Classes.ascii-space c)) (not (Classes.special c))))) no

  high-not-space-flag : ∀ c → (c <ᵇ 128) ≡ false → space-flag c ≡ false
  high-not-space-flag c no =
    cong (λ b → and b (and (Classes.ascii-space c) (and (not (c == 10)) (not (c == 13))))) no

  high-above : ∀ c → (c <ᵇ 128) ≡ false → (127 <ᵇ c) ≡ true
  high-above c no = <ᵇ-of (high-byte c no)

  -- The conditions under which `scan_ascii` reaches `scan_word`.
  reach-intro : ∀ (a b d e f g h i : Bool) → a ≡ true → b ≡ false → d ≡ false → e ≡ false →
    f ≡ false → g ≡ false → h ≡ false → i ≡ false →
    and a (and (not b) (and (not d) (and (not e) (and (not f) (and (not g) (and (not h) (not i))))))) ≡ true
  reach-intro true false false false false false false false refl refl refl refl refl refl refl refl = refl

  ----------------------------------------------------------------------
  -- The progress of each branch

  space-progress : ∀ p → suc p ≤ n →
    or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true →
    suc p ≤ scan-space p
  space-progress p lt starts′ = by (byte p == 32) refl
    where
    pre = skip-while n (λ b → b == 32)
    cond = λ q → and (q <ᵇ n) (or (space-flag (byte q)) (and (127 <ᵇ byte q) (unicode-space q)))
    mono-b = λ q le (_ : cond q ≡ true) → advance-mono q le
    by : ∀ b → (byte p == 32) ≡ b → suc p ≤ scan-space p
    by true blank = ≤-trans (skip-moves (λ b → b == 32) p lt blank)
      (cycle-run pre cond advance (skip-mono n _) mono-b p lt)
    by false other =
      ≤-trans (advance-progress p lt)
        (subst-≤ (cong advance (skip-stops-any n (λ b → b == 32) p other))
          (cycle-steps pre cond advance (skip-mono n _) mono-b p lt
            (subst-cond (skip-stops-any n (λ b → b == 32) p other)
              (and-true (<ᵇ-of lt) (rest starts′)))))
      where
      rest : or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true →
        or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p)) ≡ true
      rest e = trans (sym (cong (λ b → or b (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p)))) other)) e
      subst-≤ : ∀ {x y z} → x ≡ y → x ≤ z → y ≤ z
      subst-≤ refl le = le
      subst-cond : ∀ {q r} → q ≡ r → cond r ≡ true → cond q ≡ true
      subst-cond refl c = c

  word-progress : ∀ p → suc p ≤ n →
    or (word (byte p)) (and (127 <ᵇ byte p) (and (valid p) (not (unicode-space p)))) ≡ true →
    suc p ≤ scan-word p
  word-progress p lt starts′ = by (word (byte p)) refl
    where
    pre = skip-while n word
    cond = λ q → and (q <ᵇ n) (and (127 <ᵇ byte q) (and (valid q) (not (unicode-space q))))
    mono-b = λ q le (_ : cond q ≡ true) → word-step-mono q le
    by : ∀ b → word (byte p) ≡ b → suc p ≤ scan-word p
    by true w = ≤-trans (skip-moves word p lt w)
      (cycle-run pre cond word-step (skip-mono n _) mono-b p lt)
    by false other =
      ≤-trans step-moves
        (subst-≤ (cong word-step (skip-stops-any n word p other))
          (cycle-steps pre cond word-step (skip-mono n _) mono-b p lt
            (subst-cond (skip-stops-any n word p other)
              (and-true (<ᵇ-of lt)
                (trans (sym (cong (λ b → or b (and (127 <ᵇ byte p) (and (valid p) (not (unicode-space p))))) other)) starts′)))))
      where
      step-moves : suc p ≤ word-step p
      step-moves = by-choice (λ q → suc p ≤ q) (p <ᵇ n)
        (λ _ → ≤-trans (≡-≤ (sym (one p))) (+-monoʳ p (width-progress p lt)))
        (λ above → absurd (trans (sym (<ᵇ-of lt)) above))
        where
        one : ∀ m → m + 1 ≡ suc m
        one zero = refl
        one (suc m) = cong suc (one m)
        +-monoʳ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
        +-monoʳ zero x = x
        +-monoʳ (suc k) x = s≤s (+-monoʳ k x)
        absurd : ∀ {A : Set} → true ≡ false → A
        absurd ()
      subst-≤ : ∀ {x y z} → x ≡ y → x ≤ z → y ≤ z
      subst-≤ refl le = le
      subst-cond : ∀ {q r} → q ≡ r → cond r ≡ true → cond q ≡ true
      subst-cond refl c = c

  line-comment-progress : ∀ p → suc p ≤ n → byte p ≡ 45 → suc p ≤ scan-line-comment p
  line-comment-progress p lt dash =
    ≤-trans (skip-moves (plain-not 10 10) p lt (cong (plain-not 10 10) dash))
      (cycle-run (skip-while n (plain-not 10 10)) _ advance (skip-mono n _)
        (λ q le _ → advance-mono q le) p lt)

  nested-progress : ∀ o₁ o₂ c₁ c₂ p → suc p ≤ n → suc p ≤ scan-nested o₁ o₂ c₁ c₂ p
  nested-progress o₁ o₂ c₁ c₂ p lt =
    ≤-trans (advance-progress p lt)
      (≤-trans (fst′ (advance-mono (advance p) (snd′ (advance-mono p (≤-step′ lt)))))
        (fst′ (nested-mono o₁ o₂ c₁ c₂ n 1 _ (snd′ (twice p (≤-step′ lt))))))

  quoted-progress : ∀ d p → suc p ≤ n → suc p ≤ scan-quoted d p
  quoted-progress d p lt =
    ≤-trans (advance-progress p lt) (fst′ (quoted-mono d n _ (snd′ (advance-mono p (≤-step′ lt)))))

  ascii-progress : ∀ p → suc p ≤ n → (byte p <ᵇ 128) ≡ true →
    or (byte p == 32) (space-flag (byte p)) ≡ false → (byte p == 10) ≡ false →
    (byte p == 13) ≡ false → control (byte p) ≡ false → suc p ≤ scan-ascii p
  ascii-progress p lt low sp lf cr ctl =
    by-choice R (and (byte p == 45) (next-byte p == 45))
      (λ e → line-comment-progress p lt (==-true _ _ (and-left _ _ e))) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 45)) (λ _ → nested-progress 123 45 45 125 p lt) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 33)) (λ _ → nested-progress 123 33 33 125 p lt) λ _ →
    by-choice R (bumps (byte p)) (λ _ → bump-progress p lt) λ bp →
    by-choice R (byte p == 34) (λ _ → quoted-progress 34 p lt) λ q2 →
    by-choice R (byte p == 39) (λ _ → quoted-progress 39 p lt) λ q1 →
    by-choice R (and (byte p == 92) (lambda-before (suc p))) (λ _ → bump-progress p lt) λ _ →
    word-progress p lt (or-left _ (reaches-word-is-word (byte p)
      (reach-intro _ _ _ _ _ _ _ _ low sp lf cr ctl bp q2 q1)))
    where
    R = λ q → suc p ≤ q

  -- So every branch of `scan_one` moves at least one byte and stays
  -- within the source.
  scan-one-progress : ∀ p → suc p ≤ n → suc p ≤ scan-one p
  scan-one-progress p lt =
    by-choice R (byte p <ᵇ 128)
      (λ low →
        by-choice R (or (byte p == 32) (space-flag (byte p)))
          (λ sp → space-progress p lt (space-start sp)) λ sp →
        by-choice R (byte p == 10) (λ _ → ≤-refl (suc p)) λ lf →
        by-choice R (byte p == 13) (λ _ → advance-progress p lt) λ cr →
        by-choice R (control (byte p)) (λ _ → advance-progress p lt) λ ctl →
        ascii-progress p lt low sp lf cr ctl)
      (λ high →
        by-choice R (and (p == 0) bom) (λ b → three (==-true p 0 (and-left _ _ b))) λ _ →
        by-choice R (not (valid p)) (λ _ → advance-progress p lt) λ ok →
        by-choice R (unicode-space p)
          (λ us → space-progress p lt
            (or-right _ (==-other 32 (≤-trans (s≤s (≤-+ʳ 32 95)) (high-byte (byte p) high)))
              (or-right _ (high-not-space-flag (byte p) high) (and-true (high-above (byte p) high) us)))) λ nus →
        word-progress p lt
          (or-right _ (high-not-word (byte p) high)
            (and-true (high-above (byte p) high) (and-true (valid-of ok) (not-true nus)))))
    where
    R = λ q → suc p ≤ q
    three : p ≡ 0 → suc p ≤ 3
    three refl = s≤s z≤n
    valid-of : not (valid p) ≡ false → valid p ≡ true
    valid-of e = by (valid p) refl e
      where
      by : ∀ b → valid p ≡ b → not b ≡ false → valid p ≡ true
      by true eq _ = eq
      by false eq ()
    space-start : or (byte p == 32) (space-flag (byte p)) ≡ true →
      or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true
    space-start e = by (byte p == 32) refl
      where
      by : ∀ b → (byte p == 32) ≡ b →
        or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true
      by true eq = or-left _ eq
      by false eq = or-right _ eq (or-left _ (trans (sym (cong (λ b → or b (space-flag (byte p))) eq)) e))

  scan-one-within : ∀ p → suc p ≤ n → scan-one p ≤ n
  scan-one-within p lt =
    by-choice R (byte p <ᵇ 128)
      (λ _ →
        by-choice R (or (byte p == 32) (space-flag (byte p))) (λ _ → snd′ (scan-space-mono p le)) λ _ →
        by-choice R (byte p == 10) (λ _ → lt) λ _ →
        by-choice R (byte p == 13) (λ _ → snd′ (advance-mono p le)) λ _ →
        by-choice R (control (byte p)) (λ _ → snd′ (advance-mono p le)) λ _ →
        snd′ (scan-ascii-mono p le))
      (λ _ →
        by-choice R (and (p == 0) bom) (λ b → <ᵇ-true 2 n (and-left _ _ (and-right (p == 0) _ b))) λ _ →
        by-choice R (not (valid p)) (λ _ → snd′ (advance-mono p le)) λ _ →
        by-choice R (unicode-space p) (λ _ → snd′ (scan-space-mono p le)) λ _ →
        snd′ (scan-word-mono p le))
    where
    R = λ q → q ≤ n
    le = ≤-step′ lt

  -- The width between consecutive boundaries.
  token-width : ℕ → ℕ
  token-width p = scan-one p ∸ p

  ∸-gap : ∀ {a c} → a ≤ c → a + (c ∸ a) ≡ c
  ∸-gap {zero} {c} z≤n = refl
  ∸-gap {suc a} {suc c} (s≤s x) = cong suc (∸-gap x)

  gap-positive : ∀ {a c} → suc a ≤ c → 1 ≤ c ∸ a
  gap-positive {zero} {suc c} (s≤s x) = s≤s z≤n
  gap-positive {suc a} {suc c} (s≤s x) = gap-positive x

  token-width-positive : ∀ p → suc p ≤ n → 1 ≤ token-width p
  token-width-positive p lt = gap-positive (scan-one-progress p lt)

  token-width-within : ∀ p → suc p ≤ n → p + token-width p ≤ n
  token-width-within p lt =
    ≤-trans (≡-≤ (∸-gap (≤-step′ (scan-one-progress p lt)))) (scan-one-within p lt)

  -- So the scanner as written tiles every source.
  scanner-tiles : Tiles 0 n (Loop.scan n token-width token-width-positive token-width-within)
  scanner-tiles = Loop.scan-tiles n token-width token-width-positive token-width-within
