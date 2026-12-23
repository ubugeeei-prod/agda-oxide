{-# OPTIONS --safe --without-K #-}

module literate where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ; _<_ to _<ᵇ_; _-_ to _∸_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import tokens using
  (sym; cong; _≤_; z≤n; s≤s; m≤n⇒m≤1+n; length; concat; Span; span; Tiles;
   done; next; _++ˢ_; tiles-++; +-assoc; slices; tiles-lossless; ≤-trans;
   ≤-refl; ≤-+ʳ; _×′_; _,′_)

-- `Literate.scan` interleaves two operations on the same position. `consume
-- kind stop` advances one decoded scalar at a time while the position is
-- below `stop` and emits one token for the range it moved over, none when
-- it did not move. `code stop` runs `scan_one` while the position is below
-- `stop`. Either may end past `stop`, when a scalar or token spans it, but
-- never past the source. Every final branch of `lines` consumes or scans to
-- the source length: `code length`, `prose length`, or `reject`, which is
-- `consume Invalid length`. So prose and delimiters are kept as comment
-- trivia, and nothing between code regions is skipped.
data Op : Set where
  consume code : ℕ → Op

data _⊎′_ (A B : Set) : Set where
  left : A → A ⊎′ B
  right : B → A ⊎′ B

module Layers (n : ℕ) (adv step : ℕ → ℕ)
              (adv-progress : ∀ p → suc p ≤ n → 1 ≤ adv p)
              (adv-within : ∀ p → suc p ≤ n → p + adv p ≤ n)
              (progress : ∀ p → suc p ≤ n → 1 ≤ step p)
              (within : ∀ p → suc p ≤ n → p + step p ≤ n) where

  -- An operation from a position: the tokens it emits and where it stops.
  record Run : Set where
    constructor ran
    field
      tokens : List Span
      stop : ℕ

  -- Move with a width function while below the target.
  mutual
    move : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
    move w zero s p = p
    move w (suc f) s p = move-if w (p <ᵇ s) f s p

    move-if : (ℕ → ℕ) → Bool → ℕ → ℕ → ℕ → ℕ
    move-if w true f s p = move w f s (p + w p)
    move-if w false f s p = p

  mutual
    code-tokens : ℕ → ℕ → ℕ → List Span
    code-tokens zero s p = []
    code-tokens (suc f) s p = code-if (p <ᵇ s) f s p

    code-if : Bool → ℕ → ℕ → ℕ → List Span
    code-if true f s p = span p (step p) ∷ code-tokens f s (p + step p)
    code-if false f s p = []

  consume-tokens : Bool → ℕ → ℕ → List Span
  consume-tokens true p q = span p (q ∸ p) ∷ []
  consume-tokens false p q = []

  operate : Op → ℕ → Run
  operate (consume s) p = ran (consume-tokens (p <ᵇ s) p (move adv n s p)) (move adv n s p)
  operate (code s) p = ran (code-tokens n s p) (move step n s p)

  run : ℕ → List Op → List Span
  run p [] = []
  run p (op ∷ ops) = Run.tokens (operate op p) ++ˢ run (Run.stop (operate op p)) ops

  -- What a move reaches: the target or beyond it, and never past the
  -- source, with enough fuel.
  <ᵇ-true : ∀ m k → (m <ᵇ k) ≡ true → suc m ≤ k
  <ᵇ-true zero (suc k) p = s≤s z≤n
  <ᵇ-true (suc m) (suc k) p = s≤s (<ᵇ-true m k p)

  <ᵇ-false : ∀ m k → (m <ᵇ k) ≡ false → k ≤ m
  <ᵇ-false m zero p = z≤n
  <ᵇ-false (suc m) (suc k) p = s≤s (<ᵇ-false m k p)

  ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
  ≡-≤ {a} refl = ≤-refl a

  +-monoʳ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
  +-monoʳ zero x = x
  +-monoʳ (suc k) x = s≤s (+-monoʳ k x)

  ≤-+ˡ : ∀ w m → m ≤ w + m
  ≤-+ˡ zero m = ≤-refl m
  ≤-+ˡ (suc w) m = m≤n⇒m≤1+n (≤-+ˡ w m)

  -- More fuel after a step of at least one byte.
  room : ∀ p f w → 1 ≤ w → p + suc f ≤ (p + w) + f
  room p f (suc w) one =
    ≤-trans (+-monoʳ p (s≤s (≤-+ˡ w f))) (≡-≤ (sym (+-assoc p (suc w) f)))

  record Reach (s p q : ℕ) : Set where
    constructor reach
    field
      after : p ≤ q
      bounded : q ≤ n
      target : suc p ≤ s → s ≤ q

  move-reach : ∀ w → (∀ p → suc p ≤ n → 1 ≤ w p) → (∀ p → suc p ≤ n → p + w p ≤ n) →
    ∀ f s p → s ≤ n → p ≤ n → n ≤ p + f → Reach s p (move w f s p)
  move-reach w pr wi zero s p sn pn enough =
    reach (≤-refl p) pn (λ lt → ≤-trans sn (≤-trans enough (≡-≤ (+-zero p))))
    where
    +-zero : ∀ m → m + zero ≡ m
    +-zero zero = refl
    +-zero (suc m) = cong suc (+-zero m)
  move-reach w pr wi (suc f) s p sn pn enough = by (p <ᵇ s) refl
    where
    by : ∀ b → (p <ᵇ s) ≡ b → Reach s p (move-if w b f s p)
    by true below = shift (move-reach w pr wi f s (p + w p) sn (wi p lt′) (≤-trans enough (room p f (w p) (pr p lt′))))
      where
      lt′ : suc p ≤ n
      lt′ = ≤-trans (<ᵇ-true p s below) sn
      shift : Reach s (p + w p) (move w f s (p + w p)) → Reach s p (move w f s (p + w p))
      shift (reach a bd tg) = reach (≤-trans (≤-+ʳ p (w p)) a) bd
        (λ _ → settle (compare′ (p + w p) s))
        where
        compare′ : ∀ m k → (k ≤ m) ⊎′ (suc m ≤ k)
        compare′ m zero = left z≤n
        compare′ zero (suc k) = right (s≤s z≤n)
        compare′ (suc m) (suc k) = lift (compare′ m k)
          where
          lift : (k ≤ m) ⊎′ (suc m ≤ k) → (suc k ≤ suc m) ⊎′ (suc (suc m) ≤ suc k)
          lift (left x) = left (s≤s x)
          lift (right x) = right (s≤s x)
        settle : (s ≤ p + w p) ⊎′ (suc (p + w p) ≤ s) → s ≤ move w f s (p + w p)
        settle (left x) = ≤-trans x a
        settle (right x) = tg x
    by false above = reach (≤-refl p) pn (λ lt → absurd lt (<ᵇ-false p s above))
      where
      absurd : suc p ≤ s → s ≤ p → s ≤ p
      absurd lt ge = ge

  -- A consume tiles the range it moved over.
  consume-tiles : ∀ s p → s ≤ n → p ≤ n →
    Tiles p (move adv n s p) (consume-tokens (p <ᵇ s) p (move adv n s p))
  consume-tiles s p sn pn = by (p <ᵇ s) refl
    where
    r = move-reach adv adv-progress adv-within n s p sn pn (≤-+ˡ p n)
    by : ∀ b → (p <ᵇ s) ≡ b → Tiles p (move adv n s p) (consume-tokens b p (move adv n s p))
    by true below = next (positive {move adv n s p} (Reach.after r) (Reach.target r (<ᵇ-true p s below)) (<ᵇ-true p s below))
      (subst-tiles (+-∸ (Reach.after r)) done)
      where
      +-∸ : ∀ {a c} → a ≤ c → a + (c ∸ a) ≡ c
      +-∸ {zero} {c} z≤n = refl
      +-∸ {suc a} {suc c} (s≤s x) = cong suc (+-∸ x)
      positive : ∀ {q} → p ≤ q → s ≤ q → suc p ≤ s → 1 ≤ q ∸ p
      positive {q} pq sq lt = gap (≤-trans lt sq)
        where
        gap : ∀ {a c} → suc a ≤ c → 1 ≤ c ∸ a
        gap {zero} {suc c} (s≤s x) = s≤s z≤n
        gap {suc a} {suc c} (s≤s x) = gap x
      subst-tiles : ∀ {a c} → a ≡ c → Tiles a a [] → Tiles a c []
      subst-tiles refl t = t
    by false above = subst-done (stays n)
      where
      stays : ∀ f → move adv f s p ≡ p
      stays zero = refl
      stays (suc f) = cong (λ b → move-if adv b f s p) above
      subst-done : ∀ {q} → q ≡ p → Tiles p q []
      subst-done refl = done

  -- A code region tiles the range its scan_one calls moved over.
  code-tiles : ∀ f s p → s ≤ n → p ≤ n → n ≤ p + f →
    Tiles p (move step f s p) (code-tokens f s p)
  code-tiles zero s p sn pn enough = done
  code-tiles (suc f) s p sn pn enough = by (p <ᵇ s) refl
    where
    by : ∀ b → (p <ᵇ s) ≡ b → Tiles p (move-if step b f s p) (code-if b f s p)
    by true below = next (progress p lt)
      (code-tiles f s (p + step p) sn (within p lt) (≤-trans enough (room p f (step p) (progress p lt))))
      where
      lt : suc p ≤ n
      lt = ≤-trans (<ᵇ-true p s below) sn
    by false above = done

  target : Op → ℕ
  target (consume s) = s
  target (code s) = s

  operate-tiles : ∀ op p → target op ≤ n → p ≤ n →
    Tiles p (Run.stop (operate op p)) (Run.tokens (operate op p)) ×′ Reach (target op) p (Run.stop (operate op p))
  operate-tiles (consume s) p sn pn =
    consume-tiles s p sn pn ,′ move-reach adv adv-progress adv-within n s p sn pn (≤-+ˡ p n)
  operate-tiles (code s) p sn pn =
    code-tiles n s p sn pn (≤-+ˡ p n) ,′ move-reach step progress within n s p sn pn (≤-+ˡ p n)

  final : ℕ → List Op → ℕ
  final p [] = p
  final p (op ∷ ops) = final (Run.stop (operate op p)) ops

  data Targets : List Op → Set where
    none : Targets []
    some : ∀ {op ops} → target op ≤ n → Targets ops → Targets (op ∷ ops)

  -- Every run of operations tiles the range from its start to where it stops.
  run-tiles : ∀ ops p → Targets ops → p ≤ n → Tiles p (final p ops) (run p ops)
  run-tiles [] p none pn = done
  run-tiles (op ∷ ops) p (some sn rest) pn = pair (operate-tiles op p sn pn)
    where
    pair : Tiles p (Run.stop (operate op p)) (Run.tokens (operate op p)) ×′ Reach (target op) p (Run.stop (operate op p)) →
      Tiles p (final p (op ∷ ops)) (run p (op ∷ ops))
    pair (t ,′ r) = tiles-++ t (run-tiles ops _ rest (Reach.bounded r))

  -- The last operation of `lines` targets the source length.
  data Ends : List Op → Set where
    here : ∀ {op} → target op ≡ n → Ends (op ∷ [])
    later : ∀ {op ops} → Ends ops → Ends (op ∷ ops)

  ends-at-n : ∀ ops p → Targets ops → Ends ops → p ≤ n → final p ops ≡ n
  ends-at-n (op ∷ []) p (some sn none) (here eq) pn =
    reached (operate-tiles op p sn pn)
    where
    antisym : ∀ {a c} → a ≤ c → c ≤ a → a ≡ c
    antisym z≤n z≤n = refl
    antisym (s≤s x) (s≤s y) = cong suc (antisym x y)
    reached : Tiles p _ _ ×′ Reach (target op) p (Run.stop (operate op p)) → Run.stop (operate op p) ≡ n
    reached (t ,′ reach after bounded tg) = antisym bounded (settle (compare-n p))
      where
      compare-n : ∀ m → (n ≤ m) ⊎′ (suc m ≤ n)
      compare-n m = cmp m n
        where
        cmp : ∀ a c → (c ≤ a) ⊎′ (suc a ≤ c)
        cmp a zero = left z≤n
        cmp zero (suc c) = right (s≤s z≤n)
        cmp (suc a) (suc c) = lift (cmp a c)
          where
          lift : (c ≤ a) ⊎′ (suc a ≤ c) → (suc c ≤ suc a) ⊎′ (suc (suc a) ≤ suc c)
          lift (left x) = left (s≤s x)
          lift (right x) = right (s≤s x)
      settle : (n ≤ p) ⊎′ (suc p ≤ n) → n ≤ Run.stop (operate op p)
      settle (left x) = ≤-trans x after
      settle (right x) = ≤-trans (≡-≤ (sym eq)) (tg (≤-trans x (≡-≤ (sym eq))))
  ends-at-n (op ∷ op′ ∷ ops) p (some sn rest) (later e) pn =
    ends-at-n (op′ ∷ ops) _ rest e (Reach.bounded (proj (operate-tiles op p sn pn)))
    where
    proj : ∀ {A B : Set} → A ×′ B → B
    proj (a ,′ b) = b

  -- So a literate scan tiles the whole source: prose, delimiters, foreign
  -- blocks and code are all kept, in order.
  layers-tiles : ∀ ops → Targets ops → Ends ops → Tiles 0 n (run 0 ops)
  layers-tiles ops targets ends =
    subst-end (ends-at-n ops 0 targets ends z≤n) (run-tiles ops 0 targets z≤n)
    where
    subst-end : ∀ {q} → q ≡ n → Tiles 0 q (run 0 ops) → Tiles 0 n (run 0 ops)
    subst-end refl t = t

-- A literate source keeps every byte: concatenating the spellings of its
-- tokens, prose and delimiters included, reproduces it.
layers-lossless : ∀ bs (adv step : ℕ → ℕ)
  (adv-progress : ∀ p → suc p ≤ length bs → 1 ≤ adv p)
  (adv-within : ∀ p → suc p ≤ length bs → p + adv p ≤ length bs)
  (progress : ∀ p → suc p ≤ length bs → 1 ≤ step p)
  (within : ∀ p → suc p ≤ length bs → p + step p ≤ length bs) ops →
  Layers.Targets (length bs) adv step adv-progress adv-within progress within ops →
  Layers.Ends (length bs) adv step adv-progress adv-within progress within ops →
  concat (slices (Layers.run (length bs) adv step adv-progress adv-within progress within 0 ops) bs) ≡ bs
layers-lossless bs adv step ap aw p w ops targets ends =
  tiles-lossless bs (Layers.layers-tiles (length bs) adv step ap aw p w ops targets ends)

-- A one-byte source with a single code region, by evaluation.
one-byte : Layers.run 1 (λ _ → 1) (λ _ → 1) (λ p lt → s≤s z≤n) (λ { zero (s≤s z≤n) → s≤s z≤n })
  (λ p lt → s≤s z≤n) (λ { zero (s≤s z≤n) → s≤s z≤n }) 0 (code 1 ∷ []) ≡ span 0 1 ∷ []
one-byte = refl
