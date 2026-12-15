{-# OPTIONS --safe --without-K #-}

module markdown.inline_emphasis where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_)
open import prelude.char using (_==ᶜ_)
open import prelude.list using (List; []; _∷_; _++_; reverse; length)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _+_; _*_; _∸_; _==ℕ_; _≤ᵇ_)
open import Agda.Builtin.Nat using (mod-helper)
open import markdown.position using (Located; Span; span; chars)
open import markdown.tree using (Inline; text; emphasis; strong; delete)
open import markdown.lines using (take; drop; last-of)

module _ {P : Set} where

  private
    L : Set
    L = Located P

    open Located using (char; at)

  ----------------------------------------------------------------------
  -- Pieces

  data Piece : Set where
    node : Inline P → Piece
    -- Literal text: the first and last source positions and the characters.
    literal : P → P → List Char → Piece
    -- A delimiter run: its character, its original length, whether it can
    -- open and close, and its remaining characters, the first apart.
    run : Char → ℕ → Bool → Bool → L → List L → Piece
    -- A link opener: whether it opens an image, whether it is still
    -- active, its characters, the first apart, and the input after `[`.
    opener : Bool → Bool → L → List L → List L → Piece

  literal-of : L → Piece
  literal-of x = literal (at x) (at x) (char x ∷ [])

  -- Literal characters as one piece.
  literal-run : L → List L → Piece
  literal-run x xs = literal (at x) (at (last-of x xs)) (chars (x ∷ xs))

  private
    concat : List (List Char) → List Char
    concat [] = []
    concat (c ∷ cs) = c ++ concat cs

    -- Pending text while pieces become nodes: the first and last position
    -- and the chunks, newest first.
    data Pending : Set where
      none : Pending
      some : P → P → List (List Char) → Pending

    add : Pending → P → P → List Char → Pending
    add none a b cs = some a b (cs ∷ [])
    add (some a _ chunks) _ b cs = some a b (cs ∷ chunks)

    flush : Pending → List (Inline P) → List (Inline P)
    flush none out = out
    flush (some a b chunks) out = text (span a b) (concat (reverse chunks)) ∷ out

    collect : Pending → List Piece → List (Inline P)
    collect p [] = flush p []
    collect p (node x ∷ ps) = flush p (x ∷ collect none ps)
    collect p (literal a b cs ∷ ps) = collect (add p a b cs) ps
    collect p (run _ _ _ _ x xs ∷ ps) =
      collect (add p (at x) (at (last-of x xs)) (chars (x ∷ xs))) ps
    collect p (opener _ _ x xs _ ∷ ps) =
      collect (add p (at x) (at (last-of x xs)) (chars (x ∷ xs))) ps

  -- The nodes of pieces in order. Unpaired delimiters and openers are text.
  to-inlines : List Piece → List (Inline P)
  to-inlines = collect none

  ----------------------------------------------------------------------
  -- Emphasis

  private
    mod3 : ℕ → ℕ
    mod3 k = mod-helper 0 2 k 2

    -- The rule of three, for an opener of original length m and a closer
    -- of original length n.
    three : Bool → Bool → ℕ → ℕ → Bool
    three opener-closes closer-opens m n =
      not (opener-closes ∨ closer-opens) ∨
      not (mod3 (m + n) ==ℕ 0) ∨ ((mod3 m ==ℕ 0) ∧ (mod3 n ==ℕ 0))

    compatible : Char → ℕ → Bool → ℕ → Piece → Bool
    compatible c n closer-opens remaining (run d m o cl y ys) =
      (c ==ᶜ d) ∧ o ∧ choose (c ==ᶜ '~')
      where
      choose : Bool → Bool
      choose true = suc (length ys) ==ℕ remaining
      choose false = three cl closer-opens m n
    compatible c n closer-opens remaining _ = false

    -- The nearest compatible opener: the pieces above it in document
    -- order, and the pieces below.
    find-opener : Char → ℕ → Bool → ℕ → List Piece → List Piece →
      Maybe (List Piece × Piece × List Piece)
    find-step : Char → ℕ → Bool → ℕ → List Piece → Piece → List Piece → Bool →
      Maybe (List Piece × Piece × List Piece)
    find-opener c n co k above [] = nothing
    find-opener c n co k above (p ∷ ps) = find-step c n co k above p ps (compatible c n co k p)
    find-step c n co k above p ps true = just (above , p , ps)
    find-step c n co k above p ps false = find-opener c n co k (p ∷ above) ps

    -- The run that remains after taking `k` characters from the start.
    rest-run : Char → ℕ → Bool → Bool → ℕ → L → List L → Maybe Piece
    rest-run c n o cl k x xs = from (drop k (x ∷ xs))
      where
      from : List L → Maybe Piece
      from [] = nothing
      from (y ∷ ys) = just (run c n o cl y ys)

    -- The run that remains after taking `k` characters from the end.
    rest-opener : Char → ℕ → Bool → Bool → ℕ → L → List L → Maybe Piece
    rest-opener c n o cl k x xs = from (reverse (drop k (reverse (x ∷ xs))))
      where
      from : List L → Maybe Piece
      from [] = nothing
      from (y ∷ ys) = just (run c n o cl y ys)

    -- The first of the last `k` characters.
    from-end : ℕ → L → List L → L
    from-end k x xs = pick (reverse (take k (reverse (x ∷ xs))))
      where
      pick : List L → L
      pick [] = x
      pick (y ∷ _) = y

    push : Maybe Piece → List Piece → List Piece
    push (just p) ps = p ∷ ps
    push nothing ps = ps

  -- Process the delimiters among pieces, given in order. `stack` holds the
  -- processed pieces, newest first.
  process : ℕ → List Piece → List Piece → List Piece
  private
    closing : ℕ → List Piece → Char → ℕ → Bool → L → List L → List Piece → List Piece
    paired : ℕ → List Piece → Char → ℕ → Bool → L → List L → List Piece →
      Maybe (List Piece × Piece × List Piece) → List Piece
    unpaired : ℕ → List Piece → Char → ℕ → Bool → L → List L → List Piece → Bool → List Piece
    wrapped : ℕ → List Piece → Char → ℕ → Bool → L → List L → List Piece →
      List Piece → List Piece → Char → ℕ → Bool → Bool → L → List L → List Piece
    resume : ℕ → List Piece → Char → ℕ → Bool → List Piece → Maybe Piece → List Piece

  process zero stack ps = reverse stack ++ ps
  process (suc f) stack [] = reverse stack
  process (suc f) stack (run c n o true x xs ∷ ps) = closing f stack c n o x xs ps
  process (suc f) stack (p ∷ ps) = process f (p ∷ stack) ps

  closing f stack c n o x xs ps =
    paired f stack c n o x xs ps (find-opener c n o (suc (length xs)) [] stack)

  paired f stack c n o x xs ps nothing = unpaired f stack c n o x xs ps o
  paired f stack c n o x xs ps (just (above , run d m o′ cl′ y ys , below)) =
    wrapped f stack c n o x xs ps above below d m o′ cl′ y ys
  paired f stack c n o x xs ps (just (above , _ , below)) =
    process f (literal-run x xs ∷ stack) ps

  unpaired f stack c n o x xs ps true = process f (run c n o true x xs ∷ stack) ps
  unpaired f stack c n o x xs ps false = process f (literal-run x xs ∷ stack) ps

  wrapped f stack c n o x xs ps above below d m o′ cl′ y ys =
    resume f (node (wrap (span (at (from-end use y ys)) (at (last-of x (take (use ∸ 1) xs))))) ∷
              push (rest-opener d m o′ cl′ use y ys) below)
      c n o ps (rest-run c n o true use x xs)
    where
    use : ℕ
    use = choose (c ==ᶜ '~') ((2 ≤ᵇ suc (length xs)) ∧ (2 ≤ᵇ suc (length ys)))
      where
      choose : Bool → Bool → ℕ
      choose true _ = suc (length xs)
      choose false true = 2
      choose false false = 1
    inside : List (Inline P)
    inside = to-inlines above
    wrap : Span P → Inline P
    wrap s = pick (c ==ᶜ '~') (use ==ℕ 2)
      where
      pick : Bool → Bool → Inline P
      pick true _ = delete s inside
      pick false true = strong s inside
      pick false false = emphasis s inside

  resume zero stack c n o ps _ = reverse stack ++ ps
  resume (suc f) stack c n o ps (just (run _ _ _ _ x xs)) = closing f stack c n o x xs ps
  resume (suc f) stack c n o ps _ = process f stack ps

  -- Emphasis over pieces in order.
  emphasize : List Piece → List Piece
  emphasize ps = process (suc (2 * weight ps)) [] ps
    where
    weight : List Piece → ℕ
    weight [] = 0
    weight (run _ _ _ _ _ xs ∷ ps) = suc (suc (length xs)) + weight ps
    weight (_ ∷ ps) = suc (weight ps)
