{-# OPTIONS --safe --without-K #-}

module sexp where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import proof_prelude
  using ( _++_; _ʳ++_; reverse; ++-assoc; ++-identityʳ; reverse-involutive
        ; sym; trans; cong; cong₂; subst; if_then_else_; if-true; if-false
        ; decide; ⊥; ⊥-elim; _⊎_; inj₁; inj₂; _≤_; z≤n; s≤s; _<_; ≤-trans
        ; ≤-<-absurd; compare; +-identityʳ; +-suc; +-assoc; ≤-refl; ≤-+ʳ
        ; +-monoʳ )

-- The reader is a loop over tokens with an explicit stack: one frame of
-- children read so far, in reverse, for every group that is still open. This
-- file proves that the loop reads back exactly what was written.

data Token : Set where
  ⟨ ⟩ : Token
  atom : ℕ → Token

data Value : Set where
  leaf : ℕ → Value
  node : List Value → Value

------------------------------------------------------------------------
-- Writing and reading

mutual
  write : Value → List Token
  write (leaf n) = atom n ∷ []
  write (node vs) = ⟨ ∷ (writes vs ++ (⟩ ∷ []))

  writes : List Value → List Token
  writes [] = []
  writes (v ∷ vs) = write v ++ writes vs

-- The loop. It recurses on the tokens only: the depth of the input is the
-- length of the stack, never the depth of the recursion.
run : (stack : List (List Value)) (current : List Value) → List Token →
      Maybe (List Value)
run stack current (atom n ∷ ts) = run stack (leaf n ∷ current) ts
run stack current (⟨ ∷ ts) = run (current ∷ stack) [] ts
run [] current (⟩ ∷ ts) = nothing
run (outer ∷ stack) current (⟩ ∷ ts) = run stack (node (reverse current) ∷ outer) ts
run [] current [] = just (reverse current)
run (outer ∷ stack) current [] = nothing

read : List Token → Maybe (List Value)
read = run [] []

------------------------------------------------------------------------
-- Reading what was written

-- Reading the tokens of a value, in any state and before any further input,
-- pushes exactly that value; reading those of a sequence pushes its values
-- in order.
mutual
  run-write : ∀ v stack current ts →
    run stack current (write v ++ ts) ≡ run stack (v ∷ current) ts
  run-write (leaf n) stack current ts = refl
  run-write (node vs) stack current ts
    rewrite ++-assoc (writes vs) (⟩ ∷ []) ts
          | run-writes vs (current ∷ stack) [] (⟩ ∷ ts)
          | reverse-involutive vs = refl

  run-writes : ∀ vs stack current ts →
    run stack current (writes vs ++ ts) ≡ run stack (vs ʳ++ current) ts
  run-writes [] stack current ts = refl
  run-writes (v ∷ vs) stack current ts
    rewrite ++-assoc (write v) (writes vs) ts
          | run-write v stack current (writes vs ++ ts)
          | run-writes vs stack (v ∷ current) ts = refl

-- The same with no input to follow.
run-writes-end : ∀ vs stack current →
  run stack current (writes vs) ≡ run stack (vs ʳ++ current) []
run-writes-end vs stack current =
  trans (cong (run stack current) (sym (++-identityʳ (writes vs))))
        (run-writes vs stack current [])

-- The round trip: a written sequence of values is read back unchanged.
read-writes : ∀ vs → read (writes vs) ≡ just vs
read-writes vs =
  trans (run-writes-end vs [] []) (cong just (reverse-involutive vs))

-- In particular one value is read back as that value alone.
read-write : ∀ v → read (write v) ≡ just (v ∷ [])
read-write v =
  trans (cong read (sym (++-identityʳ (write v)))) (run-write v [] [] [])

------------------------------------------------------------------------
-- Rejecting what was not written

-- A closing parenthesis with no open group is refused, whatever follows.
unexpected-close : ∀ current ts → run [] current (⟩ ∷ ts) ≡ nothing
unexpected-close current ts = refl

-- A group that is never closed is refused, however well-formed its contents.
unclosed : ∀ vs → read (⟨ ∷ writes vs) ≡ nothing
unclosed vs = run-writes-end vs ([] ∷ []) []

-- So is one closed once too often.
overclosed : ∀ vs ts → read (writes vs ++ (⟩ ∷ ts)) ≡ nothing
overclosed vs ts = run-writes vs [] [] (⟩ ∷ ts)

------------------------------------------------------------------------
-- Bounds on nesting and size

-- What Sexp.parse_many ends with: the values, Error, or Resource_exhausted.
data Result : Set where
  values : List Value → Result
  malformed : Result
  exhausted : Result

-- The answer of the unbounded loop as a result.
lift : Maybe (List Value) → Result
lift (just vs) = values vs
lift nothing = malformed

-- How deeply a value nests, and how many values parse_many counts for it:
-- one for every atom and one for every group.
max : ℕ → ℕ → ℕ
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

mutual
  depth : Value → ℕ
  depth (leaf n) = zero
  depth (node vs) = suc (depths vs)

  depths : List Value → ℕ
  depths [] = zero
  depths (v ∷ vs) = max (depth v) (depths vs)

mutual
  size : Value → ℕ
  size (leaf n) = 1
  size (node vs) = suc (sizes vs)

  sizes : List Value → ℕ
  sizes [] = zero
  sizes (v ∷ vs) = size v + sizes vs

-- parse_many with its limits. [d] counts the open groups and [c] the values
-- read so far. Each is compared with its limit before it grows, as the `(`
-- case and [count ()] do, and a closing parenthesis gives one level back.
module Bounded (max-depth max-values : ℕ) where

  bounded-run : (d c : ℕ) (stack : List (List Value)) (current : List Value) →
    List Token → Result
  bounded-run d c stack current (atom n ∷ ts) =
    if c == max-values then exhausted
    else bounded-run d (suc c) stack (leaf n ∷ current) ts
  bounded-run d c stack current (⟨ ∷ ts) =
    if d == max-depth then exhausted
    else (if c == max-values then exhausted
          else bounded-run (suc d) (suc c) (current ∷ stack) [] ts)
  bounded-run d c [] current (⟩ ∷ ts) = malformed
  bounded-run d c (outer ∷ stack) current (⟩ ∷ ts) =
    bounded-run (d - 1) c stack (node (reverse current) ∷ outer) ts
  bounded-run d c [] current [] = values (reverse current)
  bounded-run d c (outer ∷ stack) current [] = malformed

  bounded-read : List Token → Result
  bounded-read = bounded-run 0 0 [] []

  -- The limits only refuse: whenever the bounded loop does not stop with
  -- Resource_exhausted, it ends exactly as the unbounded loop does.
  data Refines : Result → Maybe (List Value) → Set where
    agrees : ∀ m → Refines (lift m) m
    refuses : ∀ m → Refines exhausted m

  refine-if : ∀ b {r} m → Refines r m → Refines (if b then exhausted else r) m
  refine-if true m p = refuses m
  refine-if false m p = p

  limits-only-refuse : ∀ d c stack current ts →
    Refines (bounded-run d c stack current ts) (run stack current ts)
  limits-only-refuse d c stack current (atom n ∷ ts) =
    refine-if (c == max-values) _
      (limits-only-refuse d (suc c) stack (leaf n ∷ current) ts)
  limits-only-refuse d c stack current (⟨ ∷ ts) =
    refine-if (d == max-depth) _
      (refine-if (c == max-values) _
        (limits-only-refuse (suc d) (suc c) (current ∷ stack) [] ts))
  limits-only-refuse d c [] current (⟩ ∷ ts) = agrees nothing
  limits-only-refuse d c (outer ∷ stack) current (⟩ ∷ ts) =
    limits-only-refuse (d - 1) c stack (node (reverse current) ∷ outer) ts
  limits-only-refuse d c [] current [] = agrees (just (reverse current))
  limits-only-refuse d c (outer ∷ stack) current [] = agrees nothing

  read-refines : ∀ ts → Refines (bounded-read ts) (read ts)
  read-refines = limits-only-refuse 0 0 [] []

------------------------------------------------------------------------
-- Order on counts

-- The tests the loop makes against its limits.
differs : ∀ {m n} → m < n → (m == n) ≡ false
differs {zero} (s≤s z≤n) = refl
differs {suc m} (s≤s p) = differs p

below : ∀ {m n} → m ≤ n → (m == n) ≡ false → m < n
below {zero} {zero} z≤n ()
below {zero} {suc n} z≤n eq = s≤s z≤n
below (s≤s p) eq = s≤s (below p eq)

+-one : ∀ n → n + 1 ≡ suc n
+-one n = trans (+-suc n zero) (cong suc (+-identityʳ n))

max-left : ∀ m n → m ≤ max m n
max-left zero n = z≤n
max-left (suc m) zero = ≤-refl (suc m)
max-left (suc m) (suc n) = s≤s (max-left m n)

max-right : ∀ m n → n ≤ max m n
max-right zero n = ≤-refl n
max-right (suc m) zero = z≤n
max-right (suc m) (suc n) = s≤s (max-right m n)

max-split : ∀ m n → (max m n ≡ m) ⊎ (max m n ≡ n)
max-split zero n = inj₂ refl
max-split (suc m) zero = inj₁ refl
max-split (suc m) (suc n) with max-split m n
... | inj₁ p = inj₁ (cong suc p)
... | inj₂ q = inj₂ (cong suc q)

------------------------------------------------------------------------
-- The limits are exact

module Exact (max-depth max-values : ℕ) where

  open Bounded max-depth max-values using (bounded-run; bounded-read)

  -- Reading a value that stays within both limits pushes it and adds its
  -- count, just as the unbounded loop pushes it.
  mutual
    within-write : ∀ v d c stack current ts →
      d + depth v ≤ max-depth → c + size v ≤ max-values →
      bounded-run d c stack current (write v ++ ts) ≡
      bounded-run d (c + size v) stack (v ∷ current) ts
    within-write (leaf n) d c stack current ts dd cc =
      trans (if-false (differs (subst (λ k → k ≤ max-values) (+-one c) cc)))
        (cong (λ k → bounded-run d k stack (leaf n ∷ current) ts)
          (sym (+-one c)))
    within-write (node vs) d c stack current ts dd cc =
      trans (if-false (differs (≤-trans (s≤s (≤-+ʳ d (depths vs))) dd′)))
      (trans (if-false (differs (≤-trans (s≤s (≤-+ʳ c (sizes vs))) cc′)))
      (trans (cong (bounded-run (suc d) (suc c) (current ∷ stack) [])
                (++-assoc (writes vs) (⟩ ∷ []) ts))
      (trans (within-writes vs (suc d) (suc c) (current ∷ stack) [] (⟩ ∷ ts)
                dd′ cc′)
        (cong₂ (λ k w → bounded-run d k stack (node w ∷ current) ts)
          (sym (+-suc c (sizes vs))) (reverse-involutive vs)))))
      where
      dd′ : suc (d + depths vs) ≤ max-depth
      dd′ = subst (λ k → k ≤ max-depth) (+-suc d (depths vs)) dd
      cc′ : suc (c + sizes vs) ≤ max-values
      cc′ = subst (λ k → k ≤ max-values) (+-suc c (sizes vs)) cc

    within-writes : ∀ vs d c stack current ts →
      d + depths vs ≤ max-depth → c + sizes vs ≤ max-values →
      bounded-run d c stack current (writes vs ++ ts) ≡
      bounded-run d (c + sizes vs) stack (vs ʳ++ current) ts
    within-writes [] d c stack current ts dd cc =
      cong (λ k → bounded-run d k stack current ts) (sym (+-identityʳ c))
    within-writes (v ∷ vs) d c stack current ts dd cc =
      trans (cong (bounded-run d c stack current)
               (++-assoc (write v) (writes vs) ts))
      (trans (within-write v d c stack current (writes vs ++ ts)
                (≤-trans (+-monoʳ d (max-left (depth v) (depths vs))) dd)
                (≤-trans (+-monoʳ c (≤-+ʳ (size v) (sizes vs))) cc))
      (trans (within-writes vs d (c + size v) stack (v ∷ current) ts
                (≤-trans (+-monoʳ d (max-right (depth v) (depths vs))) dd)
                (subst (λ k → k ≤ max-values)
                  (sym (+-assoc c (size v) (sizes vs))) cc))
        (cong (λ k → bounded-run d k stack (vs ʳ++ (v ∷ current)) ts)
          (+-assoc c (size v) (sizes vs)))))

  -- A value that goes past either limit, from any state within both, stops
  -- the loop with Resource_exhausted, whatever follows it.
  Exceeds : ℕ → ℕ → ℕ → ℕ → Set
  Exceeds d c a s = (max-depth < d + a) ⊎ (max-values < c + s)

  no-excess : ∀ {d c a s} → d + a ≤ max-depth → c + s ≤ max-values →
    Exceeds d c a s → ⊥
  no-excess dd cc (inj₁ over) = ≤-<-absurd dd over
  no-excess dd cc (inj₂ over) = ≤-<-absurd cc over

  mutual
    beyond-write : ∀ v d c stack current ts →
      d ≤ max-depth → c ≤ max-values → Exceeds d c (depth v) (size v) →
      bounded-run d c stack current (write v ++ ts) ≡ exhausted
    beyond-write (leaf n) d c stack current ts dd cc over =
      decide (c == max-values) if-true λ cne →
        ⊥-elim (no-excess {d} {c} {0} {1}
          (subst (λ k → k ≤ max-depth) (sym (+-identityʳ d)) dd)
          (subst (λ k → k ≤ max-values) (sym (+-one c)) (below cc cne))
          over)
    beyond-write (node vs) d c stack current ts dd cc over =
      decide (d == max-depth) if-true λ dne →
      trans (if-false dne) (decide (c == max-values) if-true λ cne →
      trans (if-false cne)
      (trans (cong (bounded-run (suc d) (suc c) (current ∷ stack) [])
                (++-assoc (writes vs) (⟩ ∷ []) ts))
        (beyond-writes vs (suc d) (suc c) (current ∷ stack) [] (⟩ ∷ ts)
          (below dd dne) (below cc cne) (inward over))))
      where
      inward : Exceeds d c (suc (depths vs)) (suc (sizes vs)) →
        Exceeds (suc d) (suc c) (depths vs) (sizes vs)
      inward (inj₁ p) = inj₁ (subst (λ k → max-depth < k) (+-suc d (depths vs)) p)
      inward (inj₂ q) = inj₂ (subst (λ k → max-values < k) (+-suc c (sizes vs)) q)

    beyond-writes : ∀ vs d c stack current ts →
      d ≤ max-depth → c ≤ max-values → Exceeds d c (depths vs) (sizes vs) →
      bounded-run d c stack current (writes vs ++ ts) ≡ exhausted
    beyond-writes [] d c stack current ts dd cc over =
      ⊥-elim (no-excess {d} {c} {0} {0}
        (subst (λ k → k ≤ max-depth) (sym (+-identityʳ d)) dd)
        (subst (λ k → k ≤ max-values) (sym (+-identityʳ c)) cc)
        over)
    beyond-writes (v ∷ vs) d c stack current ts dd cc over =
      trans (cong (bounded-run d c stack current)
               (++-assoc (write v) (writes vs) ts))
        (beyond-next v vs d c stack current ts dd cc over
          (compare (d + depth v) max-depth) (compare (c + size v) max-values))

    -- The first value either fits, and then the rest goes past a limit, or
    -- goes past one itself.
    beyond-next : ∀ v vs d c stack current ts →
      d ≤ max-depth → c ≤ max-values →
      Exceeds d c (max (depth v) (depths vs)) (size v + sizes vs) →
      (d + depth v ≤ max-depth) ⊎ (max-depth < d + depth v) →
      (c + size v ≤ max-values) ⊎ (max-values < c + size v) →
      bounded-run d c stack current (write v ++ (writes vs ++ ts)) ≡ exhausted
    beyond-next v vs d c stack current ts dd cc over (inj₁ fd) (inj₁ fc) =
      trans (within-write v d c stack current (writes vs ++ ts) fd fc)
        (beyond-writes vs d (c + size v) stack (v ∷ current) ts dd fc
          (rest over (max-split (depth v) (depths vs))))
      where
      rest : Exceeds d c (max (depth v) (depths vs)) (size v + sizes vs) →
        (max (depth v) (depths vs) ≡ depth v) ⊎
        (max (depth v) (depths vs) ≡ depths vs) →
        Exceeds d (c + size v) (depths vs) (sizes vs)
      rest (inj₁ p) (inj₁ e) =
        ⊥-elim (≤-<-absurd fd (subst (λ k → max-depth < d + k) e p))
      rest (inj₁ p) (inj₂ e) = inj₁ (subst (λ k → max-depth < d + k) e p)
      rest (inj₂ q) split =
        inj₂ (subst (λ k → max-values < k)
          (sym (+-assoc c (size v) (sizes vs))) q)
    beyond-next v vs d c stack current ts dd cc over (inj₂ gd) fc =
      beyond-write v d c stack current (writes vs ++ ts) dd cc (inj₁ gd)
    beyond-next v vs d c stack current ts dd cc over (inj₁ fd) (inj₂ gc) =
      beyond-write v d c stack current (writes vs ++ ts) dd cc (inj₂ gc)

  -- The limits are exact: a written sequence is read back whenever its
  -- nesting and count stay within them, and refused as exhausted, never as
  -- malformed, whenever either goes past.
  read-within : ∀ vs → depths vs ≤ max-depth → sizes vs ≤ max-values →
    bounded-read (writes vs) ≡ values vs
  read-within vs dd cc =
    trans (cong bounded-read (sym (++-identityʳ (writes vs))))
      (trans (within-writes vs 0 0 [] [] [] dd cc)
        (cong values (reverse-involutive vs)))

  read-beyond : ∀ vs → (max-depth < depths vs) ⊎ (max-values < sizes vs) →
    bounded-read (writes vs) ≡ exhausted
  read-beyond vs over =
    trans (cong bounded-read (sym (++-identityʳ (writes vs))))
      (beyond-writes vs 0 0 [] [] [] z≤n z≤n over)

-- The cases of sexp_test.ml. A chain of n + 1 groups nests n + 1 deep.
nest : ℕ → Value
nest zero = node []
nest (suc n) = node (nest n ∷ [])

three-deep : Bounded.bounded-read 3 10 (writes (nest 2 ∷ [])) ≡
  values (nest 2 ∷ [])
three-deep = refl

four-deep : Bounded.bounded-read 3 10 (writes (nest 3 ∷ [])) ≡ exhausted
four-deep = refl

-- `(a b)` is three values and `(a b c)` four.
three-values : Bounded.bounded-read 9 3 (writes (node (leaf 0 ∷ leaf 1 ∷ []) ∷ []))
  ≡ values (node (leaf 0 ∷ leaf 1 ∷ []) ∷ [])
three-values = refl

four-values :
  Bounded.bounded-read 9 3 (writes (node (leaf 0 ∷ leaf 1 ∷ leaf 2 ∷ []) ∷ []))
  ≡ exhausted
four-values = refl

-- Closing a group gives its depth back to the groups after it.
depth-returned :
  Bounded.bounded-read 1 9 (writes (node (leaf 0 ∷ []) ∷ node (leaf 1 ∷ []) ∷ []))
  ≡ values (node (leaf 0 ∷ []) ∷ node (leaf 1 ∷ []) ∷ [])
depth-returned = refl

------------------------------------------------------------------------
-- Quoted atoms

-- Sexp.quoted over byte codes, from the byte after the opening quote: a
-- quote ends the atom, a backslash keeps the byte after it whatever that
-- byte is, and any other byte is kept. [output] holds the kept bytes in
-- reverse; the buffer holds them in order.
data Kind : Set where
  closing escape plain : Kind

kind : ℕ → Kind
kind b = if b == 34 then closing else (if b == 92 then escape else plain)

data Quoted : Set where
  -- The bytes of the atom and those after its closing quote.
  quoted-atom : List ℕ → List ℕ → Quoted
  unterminated incomplete-escape : Quoted

mutual
  scan : List ℕ → List ℕ → Quoted
  scan output [] = unterminated
  scan output (b ∷ bs) = scan-kind (kind b) output b bs

  scan-kind : Kind → List ℕ → ℕ → List ℕ → Quoted
  scan-kind closing output b bs = quoted-atom (reverse output) bs
  scan-kind escape output b [] = incomplete-escape
  scan-kind escape output b (e ∷ bs) = scan (e ∷ output) bs
  scan-kind plain output b bs = scan (b ∷ output) bs

-- A writer that escapes only the two bytes the reader treats specially.
escape-byte : Kind → ℕ → List ℕ
escape-byte closing b = 92 ∷ b ∷ []
escape-byte escape b = 92 ∷ b ∷ []
escape-byte plain b = b ∷ []

body : List ℕ → List ℕ
body [] = []
body (b ∷ bs) = escape-byte (kind b) b ++ body bs

-- The bytes after the opening quote of the atom written for [bs].
quoted-form : List ℕ → List ℕ
quoted-form bs = body bs ++ (34 ∷ [])

scan-byte : ∀ k b output rest → kind b ≡ k →
  scan output (escape-byte k b ++ rest) ≡ scan (b ∷ output) rest
scan-byte closing b output rest eq = refl
scan-byte escape b output rest eq = refl
scan-byte plain b output rest eq =
  cong (λ k → scan-kind k output b rest) eq

scan-body : ∀ output bs rest →
  scan output (body bs ++ rest) ≡ scan (bs ʳ++ output) rest
scan-body output [] rest = refl
scan-body output (b ∷ bs) rest =
  trans (cong (scan output) (++-assoc (escape-byte (kind b) b) (body bs) rest))
    (trans (scan-byte (kind b) b output (body bs ++ rest) refl)
      (scan-body (b ∷ output) bs rest))

-- Every byte string is the atom of its quoted form, and the reader stops at
-- the closing quote without looking at what follows.
read-quoted : ∀ bs rest → scan [] (quoted-form bs ++ rest) ≡ quoted-atom bs rest
read-quoted bs rest =
  trans (cong (scan []) (++-assoc (body bs) (34 ∷ []) rest))
    (trans (scan-body [] bs (34 ∷ rest))
      (cong (λ out → quoted-atom out rest) (reverse-involutive bs)))

-- Distinct atoms are written differently.
atom-of : Quoted → List ℕ
atom-of (quoted-atom xs rest) = xs
atom-of unterminated = []
atom-of incomplete-escape = []

quoted-form-injective : ∀ xs ys → quoted-form xs ≡ quoted-form ys → xs ≡ ys
quoted-form-injective xs ys eq =
  cong atom-of
    (trans (sym (read-quoted xs []))
      (trans (cong (λ t → scan [] (t ++ [])) eq) (read-quoted ys [])))

-- Without its closing quote the atom is unterminated, and a final
-- backslash is an incomplete escape.
unterminated-body : ∀ bs → scan [] (body bs) ≡ unterminated
unterminated-body bs =
  trans (cong (scan []) (sym (++-identityʳ (body bs)))) (scan-body [] bs [])

incomplete-body : ∀ bs → scan [] (body bs ++ (92 ∷ [])) ≡ incomplete-escape
incomplete-body bs = scan-body [] bs (92 ∷ [])

-- Splitting text into tokens, bare atoms, and comments are covered by the
-- executable cases.
