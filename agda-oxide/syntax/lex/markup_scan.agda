{-# OPTIONS --safe --without-K #-}

module markup_scan where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)

open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_; _-_ to _∸_)

open import tokens using
  (sym; cong; _≤_; z≤n; s≤s; m≤n⇒m≤1+n;
   +-assoc; ==-true; below-unequal; ≤-trans; ≤-refl; _×′_; _,′_;
   length; concat; Span; span; Tiles; done; next; slices; tiles-lossless;
   byte-at)
open import runs using (module Classes)
open import agda_scan using (module Branches)

------------------------------------------------------------------------
-- Markup modes

-- Under `--html-syntax`, `scan_one` reads the innermost frame of a mode
-- stack before it reads a byte: Agda with no frame or inside a splice,
-- text between tags, or the inside of a tag. A token may push or pop
-- frames. So the scanner that a token starts with depends on the state that
-- the tokens before it left, as well as on its own position: `begin` takes
-- the mode. The loop below takes any state, any choice of scanner from the
-- state and the position, and any change of state after a token. Its
-- tiling holds for all of them, so the frames and their transitions do not
-- matter to tiling, only that every scanner moves forward within the
-- source. Without the option the state never leaves the Agda mode, so
-- every token is the one `scan_one` scans in `Branches`.
module Moded-loop {M : Set} (n : ℕ) (step : M → ℕ → ℕ) (after : M → ℕ → M)
                  (progress : ∀ m p → suc p ≤ n → 1 ≤ step m p)
                  (within : ∀ m p → suc p ≤ n → p + step m p ≤ n) where

  mutual
    loop : ℕ → M → ℕ → List Span
    loop zero m p = []
    loop (suc f) m p = at-end (p == n) f m p

    at-end : Bool → ℕ → M → ℕ → List Span
    at-end true f m p = []
    at-end false f m p = span p (step m p) ∷ loop f (after m p) (p + step m p)

  +-zero : ∀ k → k + zero ≡ k
  +-zero zero = refl
  +-zero (suc k) = cong suc (+-zero k)

  ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
  ≡-≤ {a} refl = ≤-refl a

  antisym : ∀ {a c} → a ≤ c → c ≤ a → a ≡ c
  antisym z≤n z≤n = refl
  antisym (s≤s x) (s≤s y) = cong suc (antisym x y)

  +-monoʳ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
  +-monoʳ zero x = x
  +-monoʳ (suc k) x = s≤s (+-monoʳ k x)

  ≤-+ˡ : ∀ w k → k ≤ w + k
  ≤-+ˡ zero k = ≤-refl k
  ≤-+ˡ (suc w) k = m≤n⇒m≤1+n (≤-+ˡ w k)

  -- More fuel after a step of at least one byte.
  room : ∀ p f w → 1 ≤ w → p + suc f ≤ (p + w) + f
  room p f (suc w) one =
    ≤-trans (+-monoʳ p (s≤s (≤-+ˡ w f))) (≡-≤ (sym (+-assoc p (suc w) f)))

  -- From any state and position within the source, with enough fuel, the
  -- loop tiles the rest of the source.
  loop-tiles : ∀ f m p → p ≤ n → n ≤ p + f → Tiles p n (loop f m p)
  loop-tiles zero m p le enough =
    at-n (antisym le (≤-trans enough (≡-≤ (+-zero p))))
    where
    at-n : p ≡ n → Tiles p n []
    at-n refl = done
  loop-tiles (suc f) m p le enough = by-end (p == n) refl
    where
    by-end : ∀ b → (p == n) ≡ b → Tiles p n (at-end b f m p)
    by-end true eq = at-n (==-true p n eq)
      where
      at-n : p ≡ n → Tiles p n []
      at-n refl = done
    by-end false eq =
      next (progress m p lt)
        (loop-tiles f (after m p) (p + step m p) (within m p lt)
          (≤-trans enough (room p f (step m p) (progress m p lt))))
      where
      lt : suc p ≤ n
      lt = below-unequal le eq

  -- `scan` from position 0 in a starting state, with the source length as
  -- fuel.
  scan : M → List Span
  scan m = loop n m 0

  scan-tiles : ∀ m → Tiles 0 n (scan m)
  scan-tiles m = loop-tiles n m 0 z≤n (≤-refl n)

-- Which scanner a markup mode runs.
data Mode : Set where
  agda content tag : Mode

-- The markup branches over positions, from the primitives of `Branches`.
-- `content` and `tag` are `scan_content` and `scan_tag`; `agda` is
-- `scan_one` without markup frames or inside a splice, which may open
-- markup with `html⟦`. A blank inside a tag is scanned as Agda scans it.
module Markup (n : ℕ) (byte decode-width : ℕ → ℕ)
              (valid unicode-space literal-space lambda-before : ℕ → Bool)
              (width-progress : ∀ p → suc p ≤ n → 1 ≤ decode-width p)
              (width-within : ∀ p → suc p ≤ n → p + decode-width p ≤ n) where

  open Classes using (and; or; not; word; space-flag; control)
  open Branches n byte decode-width valid unicode-space literal-space lambda-before
                width-progress width-within
    using (choose; advance; bump; cycle; next-byte; scan-nested; scan-quoted; scan-one;
           Within; Mono; stay; by-choice; ≤-step′; fst′; snd′; advance-mono;
           advance-progress; bump-mono; bump-progress; cycle-mono; scan-nested-mono;
           nested-progress; scan-quoted-mono; quoted-progress; scan-one-progress;
           scan-one-within; ∸-gap; gap-positive)

  -- `⟧` and `html⟦` in UTF-8.
  closes : ℕ → Bool
  closes q = and (suc (suc q) <ᵇ n)
    (and (byte q == 226) (and (byte (suc q) == 159) (byte (suc (suc q)) == 167)))

  opens : ℕ → Bool
  opens q = and (q + 6 <ᵇ n)
    (and (byte q == 104) (and (byte (q + 1) == 116) (and (byte (q + 2) == 109)
    (and (byte (q + 3) == 108) (and (byte (q + 4) == 226) (and (byte (q + 5) == 159)
    (byte (q + 6) == 166)))))))

  text-byte : ℕ → Bool
  text-byte q = and (q <ᵇ n) (and (not (byte q == 60)) (and (not (byte q == 123)) (not (closes q))))

  tag-delimiter : ℕ → Bool
  tag-delimiter c = or (c == 61) (or (c == 62) (or (c == 47) (or (c == 60)
    (or (c == 123) (or (c == 125) (or (c == 34) (c == 39)))))))

  tag-space : ℕ → Bool
  tag-space q = or (byte q == 32) (or (space-flag (byte q)) (or (byte q == 10)
    (or (byte q == 13) (and (127 <ᵇ byte q) (unicode-space q)))))

  name-byte : ℕ → Bool
  name-byte q = and (q <ᵇ n)
    (or (and (word (byte q)) (not (tag-delimiter (byte q))))
        (and (127 <ᵇ byte q) (and (not (closes q)) (not (unicode-space q)))))

  -- A run that takes one scalar and then every scalar the test admits.
  run : (ℕ → Bool) → ℕ → ℕ
  run t p = cycle n (λ q → q) t advance (advance p)

  open-markup : ℕ → ℕ
  open-markup p = advance (bump (bump (bump (bump p))))

  agda-step : ℕ → ℕ
  agda-step p = choose (opens p) (open-markup p) (scan-one p)

  content-step : ℕ → ℕ
  content-step p =
    choose (byte p == 60) (choose (next-byte p == 47) (bump (bump p)) (bump p))
    (choose (and (byte p == 123) (next-byte p == 45)) (scan-nested 123 45 45 125 p)
    (choose (byte p == 123) (bump p)
    (choose (closes p) (advance p)
    (run text-byte p))))

  tag-step : ℕ → ℕ
  tag-step p =
    choose (tag-space p) (scan-one p)
    (choose (byte p == 62) (bump p)
    (choose (and (byte p == 47) (next-byte p == 62)) (bump (bump p))
    (choose (byte p == 61) (bump p)
    (choose (byte p == 34) (scan-quoted 34 p)
    (choose (and (byte p == 123) (next-byte p == 45)) (scan-nested 123 45 45 125 p)
    (choose (byte p == 123) (bump p)
    (choose (closes p) (advance p)
    (choose (or (tag-delimiter (byte p)) (control (byte p))) (advance p)
    (run name-byte p)))))))))

  markup-step : Mode → ℕ → ℕ
  markup-step agda = agda-step
  markup-step content = content-step
  markup-step tag = tag-step

  ----------------------------------------------------------------------
  -- Every markup branch moves forward within the source

  Moves : ℕ → ℕ → Set
  Moves p q = (suc p ≤ q) ×′ (q ≤ n)

  -- A move followed by steps that stay within the source is a move.
  moves-then : ∀ {p q} g → Mono g → Moves p q → Moves p (g q)
  moves-then g mg (lt ,′ qn) = ≤-trans lt (fst′ (mg _ qn)) ,′ snd′ (mg _ qn)

  advance-moves : ∀ p → suc p ≤ n → Moves p (advance p)
  advance-moves p lt = advance-progress p lt ,′ snd′ (advance-mono p (≤-step′ lt))

  bump-moves : ∀ p → suc p ≤ n → Moves p (bump p)
  bump-moves p lt = bump-progress p lt ,′ snd′ (bump-mono p (≤-step′ lt))

  run-moves : ∀ t p → suc p ≤ n → Moves p (run t p)
  run-moves t p lt =
    moves-then (cycle n (λ q → q) t advance)
      (cycle-mono n (λ q → q) t advance stay (λ q le _ → advance-mono q le))
      (advance-moves p lt)

  nested-moves : ∀ p → suc p ≤ n → Moves p (scan-nested 123 45 45 125 p)
  nested-moves p lt =
    nested-progress 123 45 45 125 p lt ,′ snd′ (scan-nested-mono 123 45 45 125 p (≤-step′ lt))

  quoted-moves : ∀ p → suc p ≤ n → Moves p (scan-quoted 34 p)
  quoted-moves p lt = quoted-progress 34 p lt ,′ snd′ (scan-quoted-mono 34 p (≤-step′ lt))

  scan-one-moves : ∀ p → suc p ≤ n → Moves p (scan-one p)
  scan-one-moves p lt = scan-one-progress p lt ,′ scan-one-within p lt

  twice-moves : ∀ p → suc p ≤ n → Moves p (bump (bump p))
  twice-moves p lt = moves-then bump bump-mono (bump-moves p lt)

  markup-moves : ∀ m p → suc p ≤ n → Moves p (markup-step m p)
  markup-moves agda p lt =
    by-choice R (opens p)
      (λ _ → moves-then advance advance-mono (moves-then bump bump-mono
        (moves-then bump bump-mono (twice-moves p lt))))
      (λ _ → scan-one-moves p lt)
    where
    R = Moves p
  markup-moves content p lt =
    by-choice R (byte p == 60)
      (λ _ → by-choice R (next-byte p == 47) (λ _ → twice-moves p lt) (λ _ → bump-moves p lt)) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 45)) (λ _ → nested-moves p lt) λ _ →
    by-choice R (byte p == 123) (λ _ → bump-moves p lt) λ _ →
    by-choice R (closes p) (λ _ → advance-moves p lt) λ _ →
    run-moves text-byte p lt
    where
    R = Moves p
  markup-moves tag p lt =
    by-choice R (tag-space p) (λ _ → scan-one-moves p lt) λ _ →
    by-choice R (byte p == 62) (λ _ → bump-moves p lt) λ _ →
    by-choice R (and (byte p == 47) (next-byte p == 62)) (λ _ → twice-moves p lt) λ _ →
    by-choice R (byte p == 61) (λ _ → bump-moves p lt) λ _ →
    by-choice R (byte p == 34) (λ _ → quoted-moves p lt) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 45)) (λ _ → nested-moves p lt) λ _ →
    by-choice R (byte p == 123) (λ _ → bump-moves p lt) λ _ →
    by-choice R (closes p) (λ _ → advance-moves p lt) λ _ →
    by-choice R (or (tag-delimiter (byte p)) (control (byte p))) (λ _ → advance-moves p lt) λ _ →
    run-moves name-byte p lt
    where
    R = Moves p

  -- The width between consecutive boundaries in each mode.
  markup-width : Mode → ℕ → ℕ
  markup-width m p = markup-step m p ∸ p

  markup-width-positive : ∀ m p → suc p ≤ n → 1 ≤ markup-width m p
  markup-width-positive m p lt = gap-positive (fst′ (markup-moves m p lt))

  markup-width-within : ∀ m p → suc p ≤ n → p + markup-width m p ≤ n
  markup-width-within m p lt =
    ≤-trans (≡-≤′ (∸-gap (≤-step′ (fst′ (markup-moves m p lt))))) (snd′ (markup-moves m p lt))
    where
    ≡-≤′ : ∀ {a c} → a ≡ c → a ≤ c
    ≡-≤′ {a} refl = ≤-refl a

  -- So the scanner with markup tiles every source, whichever frames it
  -- keeps: `kind` reads the scanner from the frames and the position, and
  -- `after` is what a token does to the frames.
  markup-tiles : ∀ {M : Set} (kind : M → ℕ → Mode) (after : M → ℕ → M) (m : M) →
    Tiles 0 n (Moded-loop.scan n (λ s p → markup-width (kind s p) p) after
      (λ s p → markup-width-positive (kind s p) p) (λ s p → markup-width-within (kind s p) p) m)
  markup-tiles kind after m =
    Moded-loop.scan-tiles n (λ s p → markup-width (kind s p) p) after
      (λ s p → markup-width-positive (kind s p) p) (λ s p → markup-width-within (kind s p) p) m

-- Lexing with markup is lossless for every source, every decoder with the
-- contract of `utf8.agda`, and every way of keeping the frames.
markup-lossless : ∀ bs (decode-width : ℕ → ℕ) (valid unicode-space literal-space lambda-before : ℕ → Bool)
  (width-progress : ∀ p → suc p ≤ length bs → 1 ≤ decode-width p)
  (width-within : ∀ p → suc p ≤ length bs → p + decode-width p ≤ length bs)
  {M : Set} (kind : M → ℕ → Mode) (after : M → ℕ → M) (m : M) →
  let open Markup (length bs) (byte-at bs) decode-width valid unicode-space literal-space
                  lambda-before width-progress width-within
        using (markup-width; markup-width-positive; markup-width-within) in
  concat (slices (Moded-loop.scan (length bs) (λ s p → markup-width (kind s p) p) after
    (λ s p → markup-width-positive (kind s p) p) (λ s p → markup-width-within (kind s p) p) m) bs) ≡ bs
markup-lossless bs decode-width valid unicode-space literal-space lambda-before wp ww kind after m =
  tiles-lossless bs
    (Markup.markup-tiles (length bs) (byte-at bs) decode-width valid unicode-space literal-space
      lambda-before wp ww kind after m)
