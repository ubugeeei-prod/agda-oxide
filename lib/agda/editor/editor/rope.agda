{-# OPTIONS --safe --without-K #-}

-- The text of a document: a persistent, height-balanced tree of pieces of
-- host strings, with each node caching its length in code units and its
-- number of line breaks.
--
-- A piece never copies text. It names a string that the host supplied (a
-- chunk of the opened file, or text that was typed or pasted) and a range
-- of that string's code units, as the pieces of a piece table do. Safe
-- Agda can make strings but cannot relate a new string's characters to the
-- old ones, so the core never creates one: every byte the editor shows is a
-- slice of a host string, and the host materializes a slice with
-- `String.prototype.slice`.
module editor.rope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import prelude.bool using (Bool; true; false)
open import prelude.equality using (sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; foldl; length; take; drop; concat; map; ++-assoc; length-++)
open import prelude.logic using (_×_; _,_; fst; snd)
open import prelude.nat
  using (ℕ; zero; suc; _+_; _∸_; _<ᵇ_; _≤ᵇ_; _==ℕ_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; +-assoc; +-comm; +-identityʳ; m≤m+n; n≤1+n)
open import editor.list_facts
  using ( ==-true; ≤ᵇ-true; ≤ᵇ-false; <ᵇ-false; length-slice; length-take; take-all; drop-all
        ; take-take; drop-take; drop-drop; take-++ˡ; drop-++ˡ; take-++ʳ; drop-++ʳ; slice-split
        ; ++-[]; length-zero; ∸-zero; +-∸; ∸-+; ≤-+-left; ≤-+-right; +-mono-≤ˡ; subst-≤; _∙_ )
open import editor.units
  using ( larger; smaller; measure; count-range; nth-end; units; count; positions; positions-from
        ; break-end; is-break; bit; measure-correct; count-range-correct; nth-end-correct )

----------------------------------------------------------------------
-- Pieces and trees

-- A host string measured once: its length in code units and the offsets
-- of its line breaks, as the line starts of Monaco's piece tree buffers.
record Buffer : Set where
  constructor buffer
  field
    text : String
    size : ℕ
    feeds : List ℕ

-- `size` code units of `source`, from `start`, holding `breaks` line breaks.
record Piece : Set where
  constructor piece
  field
    source : Buffer
    start : ℕ
    size : ℕ
    breaks : ℕ

data Rope : Set where
  leaf : Piece → Rope
  node : (height size breaks : ℕ) → Rope → Rope → Rope

empty : Rope
empty = leaf (piece (buffer "" 0 []) 0 0 0)

height : Rope → ℕ
height (leaf _) = 0
height (node h _ _ _ _) = h

size : Rope → ℕ
size (leaf p) = Piece.size p
size (node _ n _ _ _) = n

breaks : Rope → ℕ
breaks (leaf p) = Piece.breaks p
breaks (node _ _ b _ _) = b

-- The only way to make a node: its cache is computed from its children.
mk : Rope → Rope → Rope
mk l r = node (suc (larger (height l) (height r))) (size l + size r) (breaks l + breaks r) l r

----------------------------------------------------------------------
-- Concatenation (the AVL join of Blelloch, Ferizovic and Sun without a
-- middle key)

private
  rotate-left : Rope → Rope
  rotate-left (node _ _ _ a (node _ _ _ b c)) = mk (mk a b) c
  rotate-left t = t

  rotate-right : Rope → Rope
  rotate-right (node _ _ _ (node _ _ _ a b) c) = mk a (mk b c)
  rotate-right t = t

  -- `a` beside a tree `t` that is at most two levels taller.
  settle-right : Rope → Rope → Rope
  settle-right a t with height t ≤ᵇ suc (height a)
  ... | true = mk a t
  ... | false = rotate-left (mk a (rotate-right t))

  lean-right : Rope → Rope → Rope
  lean-right a t with height t ≤ᵇ suc (height a)
  ... | true = mk a t
  ... | false = rotate-left (mk a t)

  settle-left : Rope → Rope → Rope
  settle-left t c with height t ≤ᵇ suc (height c)
  ... | true = mk t c
  ... | false = rotate-right (mk (rotate-left t) c)

  lean-left : Rope → Rope → Rope
  lean-left t c with height t ≤ᵇ suc (height c)
  ... | true = mk t c
  ... | false = rotate-right (mk t c)

  -- `l` is taller than `r` by more than one level.
  join-right : Rope → Rope → Rope
  join-right (leaf p) r = mk (leaf p) r
  join-right (node _ _ _ a b) r with height b ≤ᵇ suc (height r)
  ... | true = settle-right a (mk b r)
  ... | false = lean-right a (join-right b r)

  join-left : Rope → Rope → Rope
  join-left l (leaf p) = mk l (leaf p)
  join-left l (node _ _ _ b c) with height b ≤ᵇ suc (height l)
  ... | true = settle-left (mk l b) c
  ... | false = lean-left (join-left l b) c

  join : Rope → Rope → Rope
  join l r with suc (height r) <ᵇ height l
  ... | true = join-right l r
  ... | false with suc (height l) <ᵇ height r
  ...   | true = join-left l r
  ...   | false = mk l r

-- Concatenation drops empty trees, so no node has an empty child.
_⊕_ : Rope → Rope → Rope
l ⊕ r with size l ==ℕ 0
... | true = r
... | false with size r ==ℕ 0
...   | true = l
...   | false = join l r

infixr 5 _⊕_

----------------------------------------------------------------------
-- Making ropes from host strings

private
  whole : String → ℕ × List ℕ → Rope
  whole s (n , ps) = leaf (piece (buffer s n ps) 0 n (length ps))

-- A string as one piece. The host passes chunks of a bounded size, so that
-- the offsets of the breaks of one buffer stay few.
of-string : String → Rope
of-string s = whole s (measure s) ⊕ empty

private
  push : Rope → String → Rope
  push acc s = acc ⊕ of-string s

-- Chunks of a file, in order.
of-strings : List String → Rope
of-strings = foldl push empty

----------------------------------------------------------------------
-- Splitting

private
  cut : ℕ → Piece → ℕ → Rope × Rope
  cut i (piece s o n b) c = leaf (piece s o i c) , leaf (piece s (o + i) (n ∸ i) (b ∸ c))

  split-piece : ℕ → Piece → Rope × Rope
  split-piece zero p = empty , leaf p
  split-piece (suc i) p with Piece.size p ≤ᵇ suc i
  ... | true = leaf p , empty
  ... | false =
    cut (suc i) p
      (count-range (Piece.start p) (Piece.start p + suc i) (Buffer.feeds (Piece.source p)))

  after-left : Rope × Rope → Rope → Rope × Rope
  after-left (a , b) r = a , (b ⊕ r)

  before-right : Rope → Rope × Rope → Rope × Rope
  before-right l (a , b) = (l ⊕ a) , b

-- The first i code units and the rest.
split : ℕ → Rope → Rope × Rope
split i (leaf p) = split-piece i p
split i (node _ _ _ l r) with i ≤ᵇ size l
... | true = after-left (split i l) r
... | false = before-right l (split (i ∸ size l) r)

-- Replace n code units at offset i by `ins`, and return the new text with
-- the removed text, which the undo history keeps.
private
  finish : Rope → Rope → Rope × Rope → Rope × Rope
  finish a ins (removed , c) = (a ⊕ ins ⊕ c) , removed

  around : Rope → ℕ → Rope × Rope → Rope × Rope
  around ins n (a , bc) = finish a ins (split n bc)

replace : ℕ → ℕ → Rope → Rope → Rope × Rope
replace i n ins r = around ins n (split i r)

----------------------------------------------------------------------
-- The line index

-- The offset at which line j starts, counting lines from zero.
line-start : ℕ → Rope → ℕ
line-start zero r = 0
line-start (suc j) (leaf (piece s o n b)) = nth-end (suc j) o (o + n) (Buffer.feeds s)
line-start (suc j) (node _ _ _ l r) with suc j ≤ᵇ breaks l
... | true = line-start (suc j) l
... | false = size l + line-start (suc j ∸ breaks l) r

-- The line that holds offset i: the number of breaks before it.
line-of : ℕ → Rope → ℕ
line-of i (leaf (piece s o n b)) = count-range o (o + i) (Buffer.feeds s)
line-of i (node _ _ _ l r) with i ≤ᵇ size l
... | true = line-of i l
... | false = breaks l + line-of (i ∸ size l) r

-- Lines are counted from zero, so a text with b breaks has b + 1 lines.
line-count : Rope → ℕ
line-count r = suc (breaks r)

----------------------------------------------------------------------
-- Reading text back

-- Code units `from` to `to` of a host string.
record Segment : Set where
  constructor segment
  field
    source : String
    from : ℕ
    to : ℕ

private
  segments-node : ℕ → ℕ → ℕ → Rope → List Segment → List Segment
  segments-into : ℕ → ℕ → Rope → List Segment → List Segment

  segments-into i j (leaf (piece s o n b)) acc with i <ᵇ smaller j n
  ... | true = segment (Buffer.text s) (o + i) (o + smaller j n) ∷ acc
  ... | false = acc
  segments-into i j (node _ _ _ l r) acc with size l <ᵇ j
  ... | true = segments-node i j (size l) l (segments-into (i ∸ size l) (j ∸ size l) r acc)
  ... | false = segments-node i j (size l) l acc

  segments-node i j sl l acc with i <ᵇ sl
  ... | true = segments-into i (smaller j sl) l acc
  ... | false = acc

-- The segments of host strings that hold code units i to j, in order.
segments : ℕ → ℕ → Rope → List Segment
segments i j r = segments-into i j r []

----------------------------------------------------------------------
-- The text a rope stands for

slice : Piece → List ℕ
slice (piece b o n _) = take n (drop o (units (Buffer.text b)))

flatten : Rope → List ℕ
flatten (leaf p) = slice p
flatten (node _ _ _ l r) = flatten l ++ flatten r

-- A buffer as `measure` made it.
record Measured (b : Buffer) : Set where
  constructor measured
  field
    size-ok : Buffer.size b ≡ length (units (Buffer.text b))
    feeds-ok : Buffer.feeds b ≡ positions (units (Buffer.text b))

-- A piece within its buffer, with its breaks counted.
record Fits (p : Piece) : Set where
  constructor fits
  field
    buffer-ok : Measured (Piece.source p)
    within : Piece.start p + Piece.size p ≤ length (units (Buffer.text (Piece.source p)))
    breaks-ok : Piece.breaks p ≡ count (slice p)

-- Every cache agrees with the children. Heights are not constrained: they
-- only steer balancing, which affects the cost of operations, not their
-- results.
data Valid : Rope → Set where
  leaf : ∀ {p} → Fits p → Valid (leaf p)
  node : ∀ {h l r} → Valid l → Valid r →
    Valid (node h (size l + size r) (breaks l + breaks r) l r)

-- `t` is valid and stands for `xs`.
record Keeps (t : Rope) (xs : List ℕ) : Set where
  constructor keeps
  field
    valid : Valid t
    text : flatten t ≡ xs

open Keeps using (valid; text)

private
  count-++ : ∀ xs ys → count (xs ++ ys) ≡ count xs + count ys
  count-++ [] ys = refl
  count-++ (x ∷ xs) ys = cong (bit (is-break x) +_) (count-++ xs ys) ∙ sym (+-assoc (bit (is-break x)) (count xs) (count ys))

  length-positions : ∀ i xs → length (positions-from i xs) ≡ count xs
  length-positions i [] = refl
  length-positions i (x ∷ xs) with is-break x
  ... | true = cong suc (length-positions (suc i) xs)
  ... | false = length-positions (suc i) xs

  same : ∀ {t xs ys} → Keeps t xs → xs ≡ ys → Keeps t ys
  same (keeps v p) q = keeps v (p ∙ q)

-- The caches are the length and the number of breaks of the text.
size-correct : ∀ {r} → Valid r → size r ≡ length (flatten r)
size-correct (leaf {piece b o n k} (fits m w _)) = sym (length-slice o n (units (Buffer.text b)) w)
size-correct (node {l = l} {r} vl vr) =
  cong₂ _+_ (size-correct vl) (size-correct vr) ∙ sym (length-++ (flatten l) (flatten r))

breaks-correct : ∀ {r} → Valid r → breaks r ≡ count (flatten r)
breaks-correct (leaf (fits _ _ k)) = k
breaks-correct (node {l = l} {r} vl vr) =
  cong₂ _+_ (breaks-correct vl) (breaks-correct vr) ∙ sym (count-++ (flatten l) (flatten r))

empty-valid : Keeps empty []
empty-valid = keeps (leaf (fits (measured refl refl) z≤n refl)) refl

----------------------------------------------------------------------
-- Concatenation keeps the text

private
  mk-keeps : ∀ {l r xs ys} → Keeps l xs → Keeps r ys → Keeps (mk l r) (xs ++ ys)
  mk-keeps (keeps vl p) (keeps vr q) = keeps (node vl vr) (cong₂ _++_ p q)

  rotate-left-keeps : ∀ {t xs} → Keeps t xs → Keeps (rotate-left t) xs
  rotate-left-keeps k@(keeps (leaf _) _) = k
  rotate-left-keeps k@(keeps (node _ (leaf _)) _) = k
  rotate-left-keeps (keeps (node {l = a} va (node {l = b} {r = c} vb vc)) p) =
    keeps (node (node va vb) vc) (++-assoc (flatten a) (flatten b) (flatten c) ∙ p)

  rotate-right-keeps : ∀ {t xs} → Keeps t xs → Keeps (rotate-right t) xs
  rotate-right-keeps k@(keeps (leaf _) _) = k
  rotate-right-keeps k@(keeps (node (leaf _) _) _) = k
  rotate-right-keeps (keeps (node {r = c} (node {l = a} {r = b} va vb) vc) p) =
    keeps (node va (node vb vc)) (sym (++-assoc (flatten a) (flatten b) (flatten c)) ∙ p)

  settle-right-keeps : ∀ {a t xs ys} → Keeps a xs → Keeps t ys → Keeps (settle-right a t) (xs ++ ys)
  settle-right-keeps {a} {t} ka kt with height t ≤ᵇ suc (height a)
  ... | true = mk-keeps ka kt
  ... | false = rotate-left-keeps (mk-keeps ka (rotate-right-keeps kt))

  lean-right-keeps : ∀ {a t xs ys} → Keeps a xs → Keeps t ys → Keeps (lean-right a t) (xs ++ ys)
  lean-right-keeps {a} {t} ka kt with height t ≤ᵇ suc (height a)
  ... | true = mk-keeps ka kt
  ... | false = rotate-left-keeps (mk-keeps ka kt)

  settle-left-keeps : ∀ {t c xs ys} → Keeps t xs → Keeps c ys → Keeps (settle-left t c) (xs ++ ys)
  settle-left-keeps {t} {c} kt kc with height t ≤ᵇ suc (height c)
  ... | true = mk-keeps kt kc
  ... | false = rotate-right-keeps (mk-keeps (rotate-left-keeps kt) kc)

  lean-left-keeps : ∀ {t c xs ys} → Keeps t xs → Keeps c ys → Keeps (lean-left t c) (xs ++ ys)
  lean-left-keeps {t} {c} kt kc with height t ≤ᵇ suc (height c)
  ... | true = mk-keeps kt kc
  ... | false = rotate-right-keeps (mk-keeps kt kc)

  join-right-keeps : ∀ {l r} → Valid l → Valid r → Keeps (join-right l r) (flatten l ++ flatten r)
  join-right-keeps vl@(leaf _) vr = mk-keeps (keeps vl refl) (keeps vr refl)
  join-right-keeps {node _ _ _ a b} {r} (node va vb) vr with height b ≤ᵇ suc (height r)
  ... | true =
    same (settle-right-keeps (keeps va refl) (mk-keeps (keeps vb refl) (keeps vr refl)))
      (sym (++-assoc (flatten a) (flatten b) (flatten r)))
  ... | false =
    same (lean-right-keeps (keeps va refl) (join-right-keeps vb vr))
      (sym (++-assoc (flatten a) (flatten b) (flatten r)))

  join-left-keeps : ∀ {l r} → Valid l → Valid r → Keeps (join-left l r) (flatten l ++ flatten r)
  join-left-keeps vl vr@(leaf _) = mk-keeps (keeps vl refl) (keeps vr refl)
  join-left-keeps {l} {node _ _ _ b c} vl (node vb vc) with height b ≤ᵇ suc (height l)
  ... | true =
    same (settle-left-keeps (mk-keeps (keeps vl refl) (keeps vb refl)) (keeps vc refl))
      (++-assoc (flatten l) (flatten b) (flatten c))
  ... | false =
    same (lean-left-keeps (join-left-keeps vl vb) (keeps vc refl))
      (++-assoc (flatten l) (flatten b) (flatten c))

  join-keeps : ∀ {l r} → Valid l → Valid r → Keeps (join l r) (flatten l ++ flatten r)
  join-keeps {l} {r} vl vr with suc (height r) <ᵇ height l
  ... | true = join-right-keeps vl vr
  ... | false with suc (height l) <ᵇ height r
  ...   | true = join-left-keeps vl vr
  ...   | false = mk-keeps (keeps vl refl) (keeps vr refl)

  empty-text : ∀ {r} → Valid r → (size r ==ℕ 0) ≡ true → flatten r ≡ []
  empty-text {r} v p = length-zero (flatten r) (sym (size-correct v) ∙ ==-true (size r) 0 p)

-- Concatenation keeps the text and the caches.
concat-keeps : ∀ {l r xs ys} → Keeps l xs → Keeps r ys → Keeps (l ⊕ r) (xs ++ ys)
concat-keeps {l} {r} {xs} {ys} (keeps vl p) (keeps vr q) with size l ==ℕ 0 in e
... | true = keeps vr (q ∙ cong (_++ ys) (sym (sym p ∙ empty-text vl e)))
... | false with size r ==ℕ 0 in e′
...   | true = keeps vl (p ∙ sym (++-[] xs) ∙ cong (xs ++_) (sym (sym q ∙ empty-text vr e′)))
...   | false = keeps (valid (join-keeps vl vr)) (text (join-keeps vl vr) ∙ cong₂ _++_ p q)

----------------------------------------------------------------------
-- Splitting keeps the text

-- `pr` splits xs at i.
record Splits (xs : List ℕ) (i : ℕ) (pr : Rope × Rope) : Set where
  constructor splits
  field
    left : Keeps (fst pr) (take i xs)
    right : Keeps (snd pr) (drop i xs)

private
  count-++′ : ∀ xs ys → count (xs ++ ys) ≡ count xs + count ys
  count-++′ = count-++

  ≤-lhs : ∀ {m k n} → m ≡ k → m ≤ n → k ≤ n
  ≤-lhs refl p = p

  ≤-pred-step : ∀ {j n} → suc j ≤ n → j ≤ n
  ≤-pred-step {j} p = ≤-trans (n≤1+n j) p

  piece-splits : ∀ i {p} → Fits p → Splits (slice p) i (split-piece i p)
  piece-splits zero f = splits empty-valid (keeps (leaf f) refl)
  piece-splits (suc i) {piece b o n k} f@(fits m w bk) with n ≤ᵇ suc i in le
  ... | true =
    splits (keeps (leaf f) (sym (take-all (suc i) X (≤-lhs (sym ln) (≤ᵇ-true n (suc i) le)))))
           (same empty-valid (sym (drop-all (suc i) X (≤-lhs (sym ln) (≤ᵇ-true n (suc i) le)))))
    where
    us = units (Buffer.text b)
    X = take n (drop o us)
    ln : length X ≡ n
    ln = length-slice o n us w
  ... | false rewrite Measured.feeds-ok m =
    splits (keeps (leaf (fits m (≤-trans (+-mono-≤ˡ o j≤n) w) c-ok)) (sym (take-take j n (drop o us) j≤n)))
           (keeps (leaf (fits m within′ breaks′)) right-text)
    where
    j = suc i
    us = units (Buffer.text b)
    j≤n : j ≤ n
    j≤n = ≤-pred-step (≤ᵇ-false n (suc i) le)
    c-ok : count-range o (o + j) (positions us) ≡ count (take j (drop o us))
    c-ok = count-range-correct o (o + j) us (m≤m+n o j)
         ∙ cong (λ t → count (take t (drop o us))) (+-∸ o j)
    within′ : o + j + (n ∸ j) ≤ length us
    within′ = ≤-lhs (sym (+-assoc o j (n ∸ j) ∙ cong (o +_) (∸-+ j≤n))) w
    L = take j (drop o us)
    R = take (n ∸ j) (drop (o + j) us)
    breaks′ : k ∸ count-range o (o + j) (positions us) ≡ count R
    breaks′ = cong₂ _∸_ (bk ∙ cong count (sym (slice-split o j n us j≤n)) ∙ count-++ L R) c-ok
            ∙ +-∸ (count L) (count R)
    right-text : R ≡ drop j (take n (drop o us))
    right-text = cong (take (n ∸ j)) (sym (drop-drop j o us)) ∙ sym (drop-take j n (drop o us))

  after-left-splits : ∀ {xs ys i pr r} → Splits xs i pr → Keeps r ys → i ≤ length xs →
    Splits (xs ++ ys) i (after-left pr r)
  after-left-splits {xs} {ys} {i} {a , b} (splits ka kb) kr h =
    splits (same ka (sym (take-++ˡ i xs ys h))) (same (concat-keeps kb kr) (sym (drop-++ˡ i xs ys h)))

  before-right-splits : ∀ {xs ys i pr l} → Keeps l xs → Splits ys (i ∸ length xs) pr → length xs ≤ i →
    Splits (xs ++ ys) i (before-right l pr)
  before-right-splits {xs} {ys} {i} {a , b} kl (splits ka kb) h =
    splits (same (concat-keeps kl ka) (sym (take-++ʳ i xs ys h))) (same kb (sym (drop-++ʳ i xs ys h)))

  splits-at : ∀ {xs i j pr} → i ≡ j → Splits xs i pr → Splits xs j pr
  splits-at refl s = s

  splits-of : ∀ {xs ys i pr} → xs ≡ ys → Splits xs i pr → Splits ys i pr
  splits-of refl s = s

-- Splitting a valid rope at i gives the first i code units and the rest.
split-splits : ∀ i {r} → Valid r → Splits (flatten r) i (split i r)
split-splits i (leaf f) = piece-splits i f
split-splits i {node _ _ _ l r} (node vl vr) with i ≤ᵇ size l in le
... | true =
  after-left-splits (split-splits i vl) (keeps vr refl)
    (subst-≤ (size-correct vl) (≤ᵇ-true i (size l) le))
... | false =
  before-right-splits (keeps vl refl)
    (splits-at (cong (i ∸_) (size-correct vl)) (split-splits (i ∸ size l) vr))
    (≤-lhs (size-correct vl) (≤-pred-step (≤ᵇ-false i (size l) le)))

private
  finish-keeps : ∀ {a ins pr A Y B n} → Keeps a A → Keeps ins Y → Splits B n pr →
    Keeps (fst (finish a ins pr)) (A ++ Y ++ drop n B) × Keeps (snd (finish a ins pr)) (take n B)
  finish-keeps {pr = removed , c} ka ki (splits kr kc) = concat-keeps ka (concat-keeps ki kc) , kr

  around-keeps : ∀ {ins pr xs Y i} n → Splits xs i pr → Keeps ins Y →
    Keeps (fst (around ins n pr)) (take i xs ++ Y ++ drop n (drop i xs)) ×
    Keeps (snd (around ins n pr)) (take n (drop i xs))
  around-keeps {pr = a , bc} n (splits ka (keeps vbc p)) ki =
    finish-keeps ka ki (splits-of p (split-splits n vbc))

-- Replacing n code units at i by `ins`: the new text, and the removed text.
replace-keeps : ∀ i n {r ins} → Valid r → Valid ins →
  Keeps (fst (replace i n ins r)) (take i (flatten r) ++ flatten ins ++ drop n (drop i (flatten r))) ×
  Keeps (snd (replace i n ins r)) (take n (drop i (flatten r)))
replace-keeps i n vr vi = around-keeps n (split-splits i vr) (keeps vi refl)

----------------------------------------------------------------------
-- Building from strings keeps the text

private
  whole-keeps′ : ∀ s n ps → n ≡ length (units s) → ps ≡ positions (units s) →
    Keeps (whole s (n , ps)) (units s)
  whole-keeps′ s _ _ refl refl =
    keeps (leaf (fits (measured refl refl) ≤-refl
                  (length-positions 0 (units s) ∙ cong count (sym all′))))
          all′
    where
    all′ : take (length (units s)) (units s) ≡ units s
    all′ = take-all (length (units s)) (units s) ≤-refl

  whole-keeps : ∀ s → Keeps (whole s (measure s)) (units s)
  whole-keeps s = whole-keeps′ s _ _ (cong fst (measure-correct s)) (cong snd (measure-correct s))

of-string-keeps : ∀ s → Keeps (of-string s) (units s)
of-string-keeps s = same (concat-keeps (whole-keeps s) empty-valid) (++-[] (units s))

private
  fold-keeps : ∀ ss {acc xs} → Keeps acc xs → Keeps (foldl push acc ss) (xs ++ concat (map units ss))
  fold-keeps [] {xs = xs} k = same k (sym (++-[] xs))
  fold-keeps (s ∷ ss) {xs = xs} k =
    same (fold-keeps ss (concat-keeps k (of-string-keeps s)))
      (++-assoc xs (units s) (concat (map units ss)))

of-strings-keeps : ∀ ss → Keeps (of-strings ss) (concat (map units ss))
of-strings-keeps ss = fold-keeps ss empty-valid

----------------------------------------------------------------------
-- The line index agrees with the text

private
  ∸-within : ∀ i a b → i ≤ a + b → i ∸ a ≤ b
  ∸-within zero a b p rewrite ∸-zero a = z≤n
  ∸-within (suc i) zero b p = p
  ∸-within (suc i) (suc a) b (s≤s p) = ∸-within i a b p

  pred-≤ : ∀ {m n} → suc m ≤ suc n → m ≤ n
  pred-≤ (s≤s p) = p

  break-end-left : ∀ j xs ys → suc j ≤ count xs → break-end (suc j) (xs ++ ys) ≡ break-end (suc j) xs
  break-end-left j [] ys ()
  break-end-left j (x ∷ xs) ys h with is-break x
  break-end-left zero (x ∷ xs) ys h | true = refl
  break-end-left (suc j) (x ∷ xs) ys h | true = cong suc (break-end-left j xs ys (pred-≤ h))
  break-end-left j (x ∷ xs) ys h | false = cong suc (break-end-left j xs ys h)

  break-end-right : ∀ j xs ys → count xs ≤ j →
    break-end (suc j) (xs ++ ys) ≡ length xs + break-end (suc j ∸ count xs) ys
  break-end-right j [] ys h = refl
  break-end-right j (x ∷ xs) ys h with is-break x
  break-end-right (suc j) (x ∷ xs) ys (s≤s h) | true = cong suc (break-end-right j xs ys h)
  break-end-right j (x ∷ xs) ys h | false = cong suc (break-end-right j xs ys h)

-- The line holding offset i is the number of breaks before it.
line-of-correct : ∀ i {r} → Valid r → i ≤ size r → line-of i r ≡ count (take i (flatten r))
line-of-correct i (leaf {piece b o n k} (fits m w bk)) h rewrite Measured.feeds-ok m =
  count-range-correct o (o + i) us (m≤m+n o i)
  ∙ cong (λ t → count (take t (drop o us))) (+-∸ o i)
  ∙ cong count (sym (take-take i n (drop o us) h))
  where
  us = units (Buffer.text b)
line-of-correct i {node _ _ _ l r} (node vl vr) h with i ≤ᵇ size l in le
... | true =
  line-of-correct i vl (≤ᵇ-true i (size l) le)
  ∙ cong count (sym (take-++ˡ i (flatten l) (flatten r) (subst-≤ (size-correct vl) (≤ᵇ-true i (size l) le))))
... | false =
  cong₂ _+_ (breaks-correct vl)
    (line-of-correct (i ∸ size l) vr (∸-within i (size l) (size r) h)
     ∙ cong (λ t → count (take (i ∸ t) (flatten r))) (size-correct vl))
  ∙ sym (count-++ (flatten l) (take (i ∸ length (flatten l)) (flatten r)))
  ∙ cong count (sym (take-++ʳ i (flatten l) (flatten r)
      (≤-lhs (size-correct vl) (≤-pred-step (≤ᵇ-false i (size l) le)))))

-- Line j starts just after the j-th break.
line-start-correct : ∀ j {r} → Valid r → line-start j r ≡ break-end j (flatten r)
line-start-correct zero v = refl
line-start-correct (suc j) (leaf {piece b o n k} (fits m w bk)) rewrite Measured.feeds-ok m =
  nth-end-correct (suc j) o (o + n) us (m≤m+n o n) w
  ∙ cong (λ t → break-end (suc j) (take t (drop o us))) (+-∸ o n)
  where
  us = units (Buffer.text b)
line-start-correct (suc j) {node _ _ _ l r} (node vl vr) with suc j ≤ᵇ breaks l in le
... | true =
  line-start-correct (suc j) vl
  ∙ sym (break-end-left j (flatten l) (flatten r) (subst-≤ (breaks-correct vl) (≤ᵇ-true (suc j) (breaks l) le)))
... | false =
  cong₂ _+_ (size-correct vl)
    (line-start-correct (suc j ∸ breaks l) vr ∙ cong (λ t → break-end (suc j ∸ t) (flatten r)) (breaks-correct vl))
  ∙ sym (break-end-right j (flatten l) (flatten r)
      (≤-lhs (breaks-correct vl) (pred-≤ (≤ᵇ-false (suc j) (breaks l) le))))
