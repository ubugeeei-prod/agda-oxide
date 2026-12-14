{-# OPTIONS --safe --without-K #-}

-- Inline parsing after CommonMark's reference algorithm.
--
-- One left-to-right scan produces pieces: nodes that are complete (code
-- spans, autolinks, raw HTML, breaks), literal text, delimiter runs and
-- link openers. A `]` resolves the nearest opener into an inline or
-- reference link or image, processing the emphasis inside it first, or
-- leaves both brackets literal. When the scan ends, emphasis is processed
-- over the remaining pieces with the delimiter stack: each closer pairs
-- with the nearest compatible opener, by the flanking rules, the rule of
-- three and, for GFM strikethrough, equal lengths.
--
-- Raw HTML is recognized and kept as an `html` node, which the renderer
-- escapes. With `gfm` off, the GFM strikethrough, extended autolinks and
-- footnote references are literal text.
--
-- Each scan and emphasis pass takes fuel, more than the number of steps it
-- can make: every step consumes a character, a piece or a delimiter.
module markdown.inline where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import prelude.char using
  (_==ᶜ_; is-alphanumeric; is-alpha; is-punctuation; is-blank; is-digit; primCharToNat)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; map; all; any; concat-map)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _+_; _*_; _∸_; _==ℕ_; _≤ᵇ_; _<ᵇ_)
open import Agda.Builtin.Nat using (mod-helper)
open import markdown.options using (Options; Reference)
open import markdown.position using (Located; located; Span; span; chars)
open import markdown.tree using
  (Inline; text; emphasis; strong; delete; inline-code; hard-break; link; image;
   footnote-reference; html)
open import markdown.lines using
  (is; blank; span-while; drop-while; starts-with; head-is; count; take; drop;
   last-of; span-of; trim)
open import markdown.text using
  (unicode-space; unicode-punctuation; reference; unescape; label)

module _ {P : Set} where

  private
    L : Set
    L = Located P

    char : L → Char
    char = Located.char

    at : L → P
    at = Located.at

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

  private
    -- Literal characters as one piece.
    literal-run : L → List L → Piece
    literal-run x xs = literal (at x) (at (last-of x xs)) (chars (x ∷ xs))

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

  ----------------------------------------------------------------------
  -- Searching the input

  private
    found-inside : L → Maybe (List L × L × List L) → Maybe (List L × L × List L)
    found-inside x nothing = nothing
    found-inside x (just (ys , c , zs)) = just (x ∷ ys , c , zs)

    previous-ok : Char → Maybe Char → Bool
    previous-ok c nothing = true
    previous-ok c (just p) = not (p ==ᶜ c)

    -- A run of exactly `k` copies of `c` at the start.
    exact-run : Char → ℕ → List L → Bool
    exact-run c k xs =
      (length (take k xs) ==ℕ k) ∧ all (is c) (take k xs) ∧ not (head-is c (drop k xs))

  -- The characters before the first run of exactly `k` copies of `c` that
  -- no `c` precedes, the run's last character, and the rest.
  find-run : Char → ℕ → Maybe Char → List L → Maybe (List L × L × List L)
  find-run-at : Char → ℕ → Maybe Char → L → List L → Bool → Maybe (List L × L × List L)
  find-run c k prev [] = nothing
  find-run c k prev (x ∷ xs) =
    find-run-at c k prev x xs (is c x ∧ previous-ok c prev ∧ exact-run c (k ∸ 1) xs)
  find-run-at c k prev x xs true = just ([] , last-of x (take (k ∸ 1) xs) , drop (k ∸ 1) xs)
  find-run-at c k prev x xs false = found-inside x (find-run c k (just (char x)) xs)

  -- The characters up to the first `c`, that character, and the rest.
  find-char : Char → List L → Maybe (List L × L × List L)
  find-char-at : Char → L → List L → Bool → Maybe (List L × L × List L)
  find-char c [] = nothing
  find-char c (x ∷ xs) = find-char-at c x xs (is c x)
  find-char-at c x xs true = just ([] , x , xs)
  find-char-at c x xs false = found-inside x (find-char c xs)

  -- The rest after the first occurrence of a text.
  after-text : List Char → List L → Maybe (List L)
  after-text-at : List Char → L → List L → Bool → Maybe (List L)
  after-text t [] = nothing
  after-text t (x ∷ xs) = after-text-at t x xs (starts-with t (x ∷ xs))
  after-text-at t x xs true = just (drop (length t) (x ∷ xs))
  after-text-at t x xs false = after-text t xs

  ----------------------------------------------------------------------
  -- Link destinations, titles and labels

  private
    whitespace : L → Bool
    whitespace y = blank y ∨ is '\n' y

    skip-space : List L → List L
    skip-space = drop-while whitespace

    -- `<…>`: the characters inside and the rest.
    angle : List L → Maybe (List L × List L)
    angle-at : L → List L → Bool → Bool → Bool → Maybe (List L × List L)
    angle [] = nothing
    angle (y ∷ ys) = angle-at y ys (is '>' y) (is '\\' y) (is '<' y ∨ is '\n' y)
    angle-at y ys true _ _ = just ([] , ys)
    angle-at y [] false true _ = nothing
    angle-at y (z ∷ zs) false true _ = cons2 y z (angle zs)
      where
      cons2 : L → L → Maybe (List L × List L) → Maybe (List L × List L)
      cons2 a b (just (r , s)) = just (a ∷ b ∷ r , s)
      cons2 a b nothing = nothing
    angle-at y ys false false true = nothing
    angle-at y ys false false false = cons (angle ys)
      where
      cons : Maybe (List L × List L) → Maybe (List L × List L)
      cons (just (r , s)) = just (y ∷ r , s)
      cons nothing = nothing

    control : L → Bool
    control y = primCharToNat (char y) ≤ᵇ 32

    -- A destination without brackets: no spaces or controls, parentheses
    -- balanced to a depth of 32.
    bare : ℕ → List L → List L × List L
    bare-at : ℕ → L → List L → Bool → Bool → Bool → Bool → List L × List L
    bare depth [] = [] , []
    bare depth (y ∷ ys) =
      bare-at depth y ys (control y) (is '\\' y) (is '(' y) (is ')' y)
    bare-at depth y ys true _ _ _ = [] , y ∷ ys
    bare-at depth y [] false true _ _ = y ∷ [] , []
    bare-at depth y (z ∷ zs) false true _ _ = cons2 (bare depth zs)
      where
      cons2 : List L × List L → List L × List L
      cons2 (r , s) = y ∷ z ∷ r , s
    bare-at depth y ys false false true _ =
      if depth <ᵇ 32 then cons (bare (suc depth) ys) else ([] , y ∷ ys)
      where
      cons : List L × List L → List L × List L
      cons (r , s) = y ∷ r , s
    bare-at zero y ys false false false true = [] , y ∷ ys
    bare-at (suc depth) y ys false false false true = cons (bare depth ys)
      where
      cons : List L × List L → List L × List L
      cons (r , s) = y ∷ r , s
    bare-at depth y ys false false false false = cons (bare depth ys)
      where
      cons : List L × List L → List L × List L
      cons (r , s) = y ∷ r , s

    -- A title up to its closing character, which no unescaped `(` may
    -- precede inside a parenthesized title.
    quoted : Char → Bool → List L → Maybe (List L × List L)
    quoted-at : Char → Bool → L → List L → Bool → Bool → Bool → Maybe (List L × List L)
    quoted c parens [] = nothing
    quoted c parens (y ∷ ys) =
      quoted-at c parens y ys (is c y) (is '\\' y) (parens ∧ is '(' y)
    quoted-at c parens y ys true _ _ = just ([] , ys)
    quoted-at c parens y [] false true _ = nothing
    quoted-at c parens y (z ∷ zs) false true _ = cons2 (quoted c parens zs)
      where
      cons2 : Maybe (List L × List L) → Maybe (List L × List L)
      cons2 (just (r , s)) = just (y ∷ z ∷ r , s)
      cons2 nothing = nothing
    quoted-at c parens y ys false false true = nothing
    quoted-at c parens y ys false false false = cons (quoted c parens ys)
      where
      cons : Maybe (List L × List L) → Maybe (List L × List L)
      cons (just (r , s)) = just (y ∷ r , s)
      cons nothing = nothing

    Target : Set
    Target = List Char × Maybe (List Char) × L × List L

    -- After the destination: an optional title, then `)`.
    finish : List L → List L → Maybe Target
    finish-title : List L → Maybe (List L × List L) → Maybe Target
    close-paren : List Char → Maybe (List Char) → List L → Maybe Target
    finish d rest = choose (skip-space rest) (length (skip-space rest) <ᵇ length rest)
      where
      choose : List L → Bool → Maybe Target
      choose (y ∷ ys) spaced with is ')' y | spaced ∧ is '"' y | spaced ∧ is '\'' y | spaced ∧ is '(' y
      ... | true | _ | _ | _ = just (unescape (chars d) , nothing , y , ys)
      ... | false | true | _ | _ = finish-title d (quoted '"' false ys)
      ... | false | false | true | _ = finish-title d (quoted '\'' false ys)
      ... | false | false | false | true = finish-title d (quoted ')' true ys)
      ... | false | false | false | false = nothing
      choose [] _ = nothing
    finish-title d (just (t , rest)) = close-paren (unescape (chars d)) (just (unescape (chars t))) (skip-space rest)
    finish-title d nothing = nothing
    close-paren d t [] = nothing
    close-paren d t (y ∷ ys) with is ')' y
    ... | true = just (d , t , y , ys)
    ... | false = nothing

    -- `(destination title)` after a link's text.
    target : List L → Maybe Target
    destination : List L → Maybe Target
    target [] = nothing
    target (y ∷ ys) with is '(' y
    ... | true = destination (skip-space ys)
    ... | false = nothing
    destination [] = nothing
    destination (y ∷ ys) with is ')' y | is '<' y
    ... | true | _ = just ([] , nothing , y , ys)
    ... | false | true = from-angle (angle ys)
      where
      from-angle : Maybe (List L × List L) → Maybe Target
      from-angle (just (d , rest)) = finish d rest
      from-angle nothing = nothing
    ... | false | false = from-bare (bare 0 (y ∷ ys))
      where
      from-bare : List L × List L → Maybe Target
      from-bare ([] , _) = nothing
      from-bare (d@(_ ∷ _) , rest) = finish d rest

    -- `[label]` after a link's text: the characters inside, `]` and the
    -- rest. At most 999 characters; no unescaped brackets inside.
    link-label : List L → Maybe (List L × L × List L)
    link-label [] = nothing
    link-label (y ∷ ys) with is '[' y
    ... | true = bounded (inside ys)
      where
      inside : List L → Maybe (List L × L × List L)
      inside-at : L → List L → Bool → Bool → Bool → Maybe (List L × L × List L)
      inside [] = nothing
      inside (z ∷ zs) = inside-at z zs (is ']' z) (is '\\' z) (is '[' z)
      inside-at z zs true _ _ = just ([] , z , zs)
      inside-at z [] false true _ = nothing
      inside-at z (w ∷ ws) false true _ = found-inside z (found-inside w (inside ws))
      inside-at z zs false false true = nothing
      inside-at z zs false false false = found-inside z (inside zs)
      bounded : Maybe (List L × L × List L) → Maybe (List L × L × List L)
      bounded (just (l , c , r)) = if length l ≤ᵇ 999 then just (l , c , r) else nothing
      bounded nothing = nothing
    ... | false = nothing

  ----------------------------------------------------------------------
  -- Link reference definitions

  private
    -- Spaces and tabs, then at most one line ending, then spaces and tabs.
    line-space : List L → List L
    line-space ys = after-newline (drop-while blank ys)
      where
      after-newline : List L → List L
      after-newline [] = []
      after-newline (z ∷ zs) with is '\n' z
      ... | true = drop-while blank zs
      ... | false = z ∷ zs

    -- The rest of a line that holds only spaces and tabs: what follows
    -- its line ending.
    line-end : List L → Maybe (List L)
    line-end ys = from (drop-while blank ys)
      where
      from : List L → Maybe (List L)
      from [] = just []
      from (z ∷ zs) with is '\n' z
      ... | true = just zs
      ... | false = nothing

    Definition : Set
    Definition = Reference × L × List L

    with-title : List Char → L → List L → Maybe Definition → Maybe Definition
    with-title name close rest (just d) = just d
    with-title name close rest nothing = nothing

  -- A link reference definition at the start of a paragraph's text: the
  -- reference, its last source character, and the text after its line.
  definition : List L → Maybe Definition
  definition ys = from-label (link-label ys)
    where
    titled : List Char → List Char → List L → L → Maybe Definition
    titled name d after last = choose (line-space after) (length (line-space after) <ᵇ length after)
      where
      plain-end : Maybe Definition
      plain-end = done (line-end after)
        where
        done : Maybe (List L) → Maybe Definition
        done (just rest) = just ((name , d , nothing) , last , rest)
        done nothing = nothing
      title : Maybe (List L × List L) → Maybe Definition
      title (just (t , rest)) = done (line-end rest)
        where
        done : Maybe (List L) → Maybe Definition
        done (just more) = just ((name , d , just (unescape (chars t))) , last , more)
        done nothing = plain-end
      title nothing = plain-end
      choose : List L → Bool → Maybe Definition
      choose (z ∷ zs) true with is '"' z | is '\'' z | is '(' z
      ... | true | _ | _ = title (quoted '"' false zs)
      ... | false | true | _ = title (quoted '\'' false zs)
      ... | false | false | true = title (quoted ')' true zs)
      ... | false | false | false = plain-end
      choose _ _ = plain-end
    from-destination : List Char → List L → List Piece → Maybe Definition
    from-destination name [] _ = nothing
    from-destination name (z ∷ zs) _ with is '<' z
    ... | true = from-angle (angle zs)
      where
      from-angle : Maybe (List L × List L) → Maybe Definition
      from-angle (just (d , rest)) = titled name (unescape (chars d)) rest z
      from-angle nothing = nothing
    ... | false = from-bare (bare 0 (z ∷ zs))
      where
      from-bare : List L × List L → Maybe Definition
      from-bare ([] , _) = nothing
      from-bare (d@(w ∷ ws) , rest) = titled name (unescape (chars d)) rest (last-of w ws)
    from-colon : List Char → List L → Maybe Definition
    from-colon name [] = nothing
    from-colon name (z ∷ zs) with is ':' z
    ... | true = from-destination name (line-space zs) []
    ... | false = nothing
    from-label : Maybe (List L × L × List L) → Maybe Definition
    from-label (just (inside , close , rest)) with any (λ y → not (whitespace y)) inside
    ... | true = from-colon (label (chars inside)) rest
    ... | false = nothing
    from-label nothing = nothing

  ----------------------------------------------------------------------
  -- Autolinks and raw HTML

  private
    scheme : List Char → Bool
    scheme [] = false
    scheme (c ∷ cs) = is-alpha c ∧ go 1 cs
      where
      go : ℕ → List Char → Bool
      go-at : ℕ → Char → List Char → Bool → Bool
      go n [] = false
      go n (d ∷ ds) = go-at n d ds (d ==ᶜ ':')
      go-at n d ds true = (2 ≤ᵇ n) ∧ (n ≤ᵇ 32)
      go-at n d ds false =
        (is-alphanumeric d ∨ (d ==ᶜ '+') ∨ (d ==ᶜ '.') ∨ (d ==ᶜ '-')) ∧ go (suc n) ds

    email-local : Char → Bool
    email-local c =
      is-alphanumeric c ∨ any (c ==ᶜ_) ('.' ∷ '!' ∷ '#' ∷ '$' ∷ '%' ∷ '&' ∷ '\'' ∷ '*' ∷ '+' ∷ '/' ∷
        '=' ∷ '?' ∷ '^' ∷ '_' ∷ '`' ∷ '{' ∷ '|' ∷ '}' ∷ '~' ∷ '-' ∷ [])

    -- `local@domain` with domain labels of letters, digits and inner
    -- hyphens.
    email : List Char → Bool
    email cs = local cs
      where
      domain-label : ℕ → Bool → List Char → Bool
      domain-label-at : ℕ → Bool → Char → List Char → Bool
      domain-label n last-hyphen [] = (1 ≤ᵇ n) ∧ not last-hyphen ∧ (n ≤ᵇ 63)
      domain-label n last-hyphen (d ∷ ds) = domain-label-at n last-hyphen d ds
      domain-label-at n h d ds with d ==ᶜ '.' | is-alphanumeric d | d ==ᶜ '-'
      ... | true | _ | _ = (1 ≤ᵇ n) ∧ not h ∧ (n ≤ᵇ 63) ∧ domain-label 0 false ds
      ... | false | true | _ = domain-label (suc n) false ds
      ... | false | false | true = (1 ≤ᵇ n) ∧ domain-label (suc n) true ds
      ... | false | false | false = false
      local-rest : List Char → Bool
      local-rest [] = false
      local-rest (d ∷ ds) with d ==ᶜ '@' | email-local d
      ... | true | _ = domain-label 0 false ds
      ... | false | true = local-rest ds
      ... | false | false = false
      local : List Char → Bool
      local [] = false
      local (d ∷ ds) = email-local d ∧ local-rest ds

    mailto : List Char
    mailto = 'm' ∷ 'a' ∷ 'i' ∷ 'l' ∷ 't' ∷ 'o' ∷ ':' ∷ []

    autolink-target : List Char → Maybe (List Char)
    autolink-target cs with scheme cs | email cs
    ... | true | _ = just cs
    ... | false | true = just (mailto ++ cs)
    ... | false | false = nothing

    tag-char : L → Bool
    tag-char y = is-alphanumeric (char y) ∨ is '-' y

    attribute-start : L → Bool
    attribute-start y = is-alpha (char y) ∨ is '_' y ∨ is ':' y

    attribute-char : L → Bool
    attribute-char y = is-alphanumeric (char y) ∨ is '_' y ∨ is '.' y ∨ is ':' y ∨ is '-' y

    unquoted-char : L → Bool
    unquoted-char y =
      not (whitespace y ∨ is '"' y ∨ is '\'' y ∨ is '=' y ∨ is '<' y ∨ is '>' y ∨ is '`' y)

    drop-rest : (L → Bool) → List L → List L
    drop-rest = drop-while

    -- An attribute value after `=`: the rest after it.
    attribute-value : List L → Maybe (List L)
    attribute-value [] = nothing
    attribute-value (y ∷ ys) with is '"' y | is '\'' y | unquoted-char y
    ... | true | _ | _ = after-close '"' ys
      where
      after-close : Char → List L → Maybe (List L)
      after-close c zs = from (find-char c zs)
        where
        from : Maybe (List L × L × List L) → Maybe (List L)
        from (just (_ , _ , r)) = just r
        from nothing = nothing
    ... | false | true | _ = after-close '\'' ys
      where
      after-close : Char → List L → Maybe (List L)
      after-close c zs = from (find-char c zs)
        where
        from : Maybe (List L × L × List L) → Maybe (List L)
        from (just (_ , _ , r)) = just r
        from nothing = nothing
    ... | false | false | true = just (drop-while unquoted-char ys)
    ... | false | false | false = nothing

    -- Attributes, then an optional `/` and `>`. Each round consumes at least
    -- one character, so the fuel is the length.
    attributes : ℕ → List L → Maybe (List L)
    attributes zero ys = nothing
    attributes (suc f) ys = choose (skip-space ys) (length (skip-space ys) <ᵇ length ys)
      where
      tag-end : List L → Maybe (List L)
      tag-end [] = nothing
      tag-end (z ∷ zs) with is '>' z | is '/' z
      ... | true | _ = just zs
      ... | false | true = slash zs
        where
        slash : List L → Maybe (List L)
        slash [] = nothing
        slash (w ∷ ws) with is '>' w
        ... | true = just ws
        ... | false = nothing
      ... | false | false = nothing
      value : List L → Maybe (List L)
      value zs = from (skip-space zs)
        where
        from : List L → Maybe (List L)
        from (w ∷ ws) with is '=' w
        ... | true = continue (attribute-value (skip-space ws))
          where
          continue : Maybe (List L) → Maybe (List L)
          continue (just r) = attributes f r
          continue nothing = nothing
        ... | false = attributes f zs
        from [] = nothing
      choose : List L → Bool → Maybe (List L)
      choose [] _ = nothing
      choose (z ∷ zs) true with attribute-start z
      ... | true = value (drop-while attribute-char zs)
      ... | false = tag-end (z ∷ zs)
      choose (z ∷ zs) false = tag-end (z ∷ zs)

    -- Raw HTML after `<`: the rest after the construct.
    raw-html : List L → Maybe (List L)
    raw-html [] = nothing
    raw-html (y ∷ ys) with is '/' y | is '!' y | is '?' y | is-alpha (char y)
    ... | true | _ | _ | _ = closing-tag ys
      where
      closing-tag : List L → Maybe (List L)
      closing-tag [] = nothing
      closing-tag (z ∷ zs) with is-alpha (char z)
      ... | true = gt (skip-space (drop-while tag-char zs))
        where
        gt : List L → Maybe (List L)
        gt [] = nothing
        gt (w ∷ ws) with is '>' w
        ... | true = just ws
        ... | false = nothing
      ... | false = nothing
    ... | false | true | _ | _ = bang ys
      where
      bang : List L → Maybe (List L)
      bang zs with starts-with ('-' ∷ '-' ∷ '>' ∷ []) zs | starts-with ('-' ∷ '-' ∷ '-' ∷ '>' ∷ []) zs |
                   starts-with ('-' ∷ '-' ∷ []) zs |
                   starts-with ('[' ∷ 'C' ∷ 'D' ∷ 'A' ∷ 'T' ∷ 'A' ∷ '[' ∷ []) zs
      ... | true | _ | _ | _ = just (drop 3 zs)
      ... | false | true | _ | _ = just (drop 4 zs)
      ... | false | false | true | _ = after-text ('-' ∷ '-' ∷ '>' ∷ []) (drop 2 zs)
      ... | false | false | false | true = after-text (']' ∷ ']' ∷ '>' ∷ []) (drop 7 zs)
      ... | false | false | false | false = declaration zs
        where
        declaration : List L → Maybe (List L)
        declaration [] = nothing
        declaration (w ∷ ws) with is-alpha (char w)
        ... | true = after-text ('>' ∷ []) ws
        ... | false = nothing
    ... | false | false | true | _ = after-text ('?' ∷ '>' ∷ []) ys
    ... | false | false | false | true =
      attributes (suc (length ys)) (drop-while tag-char ys)
    ... | false | false | false | false = nothing

  -- Raw HTML after `<`: the rest after the tag, comment or declaration.
  html-after : List L → Maybe (List L)
  html-after = raw-html

  ----------------------------------------------------------------------
  -- Plain text, for image descriptions

  plain : List (Inline P) → List Char
  plain-one : Inline P → List Char
  plain [] = []
  plain (x ∷ xs) = plain-one x ++ plain xs
  plain-one (text _ cs) = cs
  plain-one (inline-code _ cs) = cs
  plain-one (emphasis _ xs) = plain xs
  plain-one (strong _ xs) = plain xs
  plain-one (delete _ xs) = plain xs
  plain-one (link _ _ _ xs) = plain xs
  plain-one (image _ _ _ alt) = alt
  plain-one (hard-break _) = '\n' ∷ []
  plain-one (footnote-reference _ l) = l
  plain-one (html _ cs) = cs

  ----------------------------------------------------------------------
  -- The scan

  private
    http : List Char
    http = 'h' ∷ 't' ∷ 't' ∷ 'p' ∷ ':' ∷ '/' ∷ '/' ∷ []

    https : List Char
    https = 'h' ∷ 't' ∷ 't' ∷ 'p' ∷ 's' ∷ ':' ∷ '/' ∷ '/' ∷ []

    www : List Char
    www = 'w' ∷ 'w' ∷ 'w' ∷ '.' ∷ []

    ftp : List Char
    ftp = 'f' ∷ 't' ∷ 'p' ∷ ':' ∷ '/' ∷ '/' ∷ []

    local-char : L → Bool
    local-char y = is-alphanumeric (char y) ∨ is '.' y ∨ is '-' y ∨ is '_' y ∨ is '+' y

    domain-char : L → Bool
    domain-char y = is-alphanumeric (char y) ∨ is '.' y ∨ is '-' y ∨ is '_' y

    -- A GFM extended email autolink at the start: the address and the rest.
    -- The domain holds a dot, does not end in `-` or `_`, and a final `.`
    -- is not part of it.
    email-run : List L → Maybe (List L × List L)
    email-run ys = local (span-while local-char ys)
      where
      domain : List L → List L → Maybe (List L × List L)
      domain name zs = checked (strip (span-while domain-char zs))
        where
        strip : List L × List L → List L × List L
        strip (d , rest) = from (reverse d)
          where
          from : List L → List L × List L
          from (w ∷ ws) with is '.' w
          ... | true = reverse ws , w ∷ rest
          ... | false = reverse (w ∷ ws) , rest
          from [] = [] , rest
        checked : List L × List L → Maybe (List L × List L)
        checked ([] , _) = nothing
        checked (d@(w ∷ ws) , rest) =
          if any (is '.') d ∧ not (is '-' (last-of w ws) ∨ is '_' (last-of w ws))
          then just (name ++ d , rest) else nothing
      local : List L × List L → Maybe (List L × List L)
      local ([] , _) = nothing
      local (name@(_ ∷ _) , at ∷ rest) with is '@' at
      ... | true = domain (name ++ at ∷ []) rest
      ... | false = nothing
      local (_ , []) = nothing

    word-start : Maybe Char → Bool
    word-start nothing = true
    word-start (just c) = not (is-alphanumeric c)

    space-or-end : Maybe Char → Bool
    space-or-end nothing = true
    space-or-end (just c) = unicode-space c

    punctuation : Maybe Char → Bool
    punctuation nothing = false
    punctuation (just c) = unicode-punctuation c

    head-char : List L → Maybe Char
    head-char [] = nothing
    head-char (y ∷ _) = just (char y)

    deactivate : List Piece → List Piece
    deactivate [] = []
    deactivate (opener false _ x xs after ∷ ps) = opener false false x xs after ∷ deactivate ps
    deactivate (p ∷ ps) = p ∷ deactivate ps

    -- The nearest opener: the pieces above it in document order, its
    -- fields, and the pieces below.
    Found : Set
    Found = List Piece × Bool × Bool × L × List L × List L × List Piece

    nearest-opener : List Piece → List Piece → Maybe Found
    nearest-opener above [] = nothing
    nearest-opener above (opener img active x xs after ∷ below) =
      just (above , img , active , x , xs , after , below)
    nearest-opener above (p ∷ ps) = nearest-opener (p ∷ above) ps

    lookup : List Char → List Reference → Maybe (List Char × Maybe (List Char))
    lookup-at : List Char → List Char → List Char → Maybe (List Char) → List Reference → Bool →
      Maybe (List Char × Maybe (List Char))
    lookup key [] = nothing
    lookup key ((name , d , t) ∷ rs) = lookup-at key name d t rs (same key name)
      where
      same : List Char → List Char → Bool
      same [] [] = true
      same (a ∷ as) (b ∷ bs) = (a ==ᶜ b) ∧ same as bs
      same _ _ = false
    lookup-at key name d t rs true = just (d , t)
    lookup-at key name d t rs false = lookup key rs

    -- The text of a GFM extended autolink and the rest: up to a space or
    -- `<`, without trailing punctuation or an unbalanced `)`.
    url-run : List L → List L × List L
    url-run ys = trail (span-while (λ y → not (whitespace y ∨ is '<' y)) ys)
      where
      trailing : L → Bool
      trailing y =
        is '?' y ∨ is '!' y ∨ is '.' y ∨ is ',' y ∨ is ':' y ∨ is '*' y ∨
        is '_' y ∨ is '~' y
      unbalanced : List L → Bool
      unbalanced url = length (prelude.list.filter (is '(') url) <ᵇ
                       length (prelude.list.filter (is ')') url)
      -- `&name;` at the end, reversed: its length, when it is one.
      entity-like : List L → ℕ
      entity-like (y ∷ ys) with is ';' y
      ... | true = after (span-while (λ z → is-alphanumeric (char z)) ys)
        where
        after : List L × List L → ℕ
        after (name@(_ ∷ _) , amp ∷ _) = if is '&' amp then suc (suc (length name)) else 0
        after _ = 0
      ... | false = 0
      entity-like [] = 0
      trim-back : ℕ → List L → List L → List L × List L
      trim-back zero url rest = reverse url , rest
      trim-back (suc f) [] rest = [] , rest
      trim-back (suc f) (y ∷ ys) rest
        with trailing y | is ')' y ∧ unbalanced (y ∷ ys) | entity-like (y ∷ ys)
      ... | true | _ | _ = trim-back f ys (y ∷ rest)
      ... | false | true | _ = trim-back f ys (y ∷ rest)
      ... | false | false | suc k =
        trim-back f (drop k ys) (reverse (take k ys) ++ y ∷ rest)
      ... | false | false | zero = reverse (y ∷ ys) , rest
      trail : List L × List L → List L × List L
      trail (url , rest) = trim-back (suc (length url)) (reverse url) rest

  module _ (opts : Options) (references : List Reference) where

    private
      gfm : Bool
      gfm = Options.gfm opts

      data Start : Set where
        escape-start code-start delimiter-start image-start bracket-start
          close-start angle-start entity-start url-start email-start space-start
          plain-start : Start

      is-some : ∀ {A : Set} → Maybe A → Bool
      is-some (just _) = true
      is-some nothing = false

      start-of : Maybe Char → L → List L → Start
      start-of prev x xs =
        if is '\\' x then escape-start
        else if is '`' x then code-start
        else if is '*' x ∨ is '_' x ∨ (gfm ∧ is '~' x) then delimiter-start
        else if is '!' x ∧ head-is '[' xs then image-start
        else if is '[' x then bracket-start
        else if is ']' x then close-start
        else if is '<' x then angle-start
        else if is '&' x then entity-start
        else if gfm ∧ word-start prev ∧
                (starts-with http (x ∷ xs) ∨ starts-with https (x ∷ xs) ∨
                 starts-with www (x ∷ xs) ∨ starts-with ftp (x ∷ xs))
        then url-start
        else if gfm ∧ word-start prev ∧ local-char x ∧ is-some (email-run (x ∷ xs))
        then email-start
        else if is ' ' x then space-start
        else plain-start

    scan : ℕ → Maybe Char → List Piece → List L → List Piece
    scan zero prev stack xs = literal-runs xs stack
      where
      literal-runs : List L → List Piece → List Piece
      literal-runs [] ps = ps
      literal-runs (y ∷ ys) ps = literal-runs ys (literal-of y ∷ ps)
    scan (suc f) prev stack [] = stack
    scan (suc f) prev stack (x ∷ xs) = dispatch (start-of prev x xs)
      where
      plain-char : List Piece
      plain-char = scan f (just (char x)) (literal-of x ∷ stack) xs

      emit : Inline P → Maybe Char → List L → List Piece
      emit n p rest = scan f p (node n ∷ stack) rest

      escape : List L → List Piece
      escape [] = plain-char
      escape (y ∷ ys) with is '\n' y | is-punctuation (char y)
      ... | true | _ = emit (hard-break (span (at x) (at y))) (just '\n') ys
      ... | false | true =
        scan f (just (char y)) (literal (at x) (at y) (char y ∷ []) ∷ stack) ys
      ... | false | false = plain-char

      code-span : List Piece
      code-span = choose (find-run '`' k (just '`') (drop (k ∸ 1) xs))
        where
        k : ℕ
        k = suc (count '`' xs)
        content : List Char → List Char
        content cs = strip (map (λ c → if c ==ᶜ '\n' then ' ' else c) cs)
          where
          spaced : List Char → Bool
          spaced [] = false
          spaced (c ∷ cs) = (c ==ᶜ ' ') ∧ ends cs ∧ not (all (_==ᶜ ' ') (c ∷ cs))
            where
            ends : List Char → Bool
            ends [] = false
            ends (d ∷ []) = d ==ᶜ ' '
            ends (d ∷ ds) = ends ds
          drop-last : List Char → List Char
          drop-last [] = []
          drop-last (d ∷ []) = []
          drop-last (d ∷ ds) = d ∷ drop-last ds
          strip : List Char → List Char
          strip [] = []
          strip (c ∷ cs) = if spaced (c ∷ cs) then drop-last cs else c ∷ cs
        choose : Maybe (List L × L × List L) → List Piece
        choose (just (inside , close , rest)) =
          emit (inline-code (span (at x) (at close)) (content (chars inside))) (just '`') rest
        choose nothing =
          scan f (just '`') (literal-run x (take (k ∸ 1) xs) ∷ stack) (drop (k ∸ 1) xs)

      delimiter : List Piece
      delimiter = choose (is '~' x ∧ (3 ≤ᵇ k))
        where
        c : Char
        c = char x
        k : ℕ
        k = suc (count c xs)
        rest : List L
        rest = drop (k ∸ 1) xs
        next : Maybe Char
        next = head-char rest
        left : Bool
        left = not (space-or-end next) ∧
               (not (punctuation next) ∨ space-or-end prev ∨ punctuation prev)
        right : Bool
        right = not (space-or-end prev) ∧
                (not (punctuation prev) ∨ space-or-end next ∨ punctuation next)
        opens : Bool
        opens = if c ==ᶜ '_' then left ∧ (not right ∨ punctuation prev) else left
        closes : Bool
        closes = if c ==ᶜ '_' then right ∧ (not left ∨ punctuation next) else right
        choose : Bool → List Piece
        choose true = scan f (just c) (literal-run x (take (k ∸ 1) xs) ∷ stack) rest
        choose false = scan f (just c) (run c k opens closes x (take (k ∸ 1) xs) ∷ stack) rest

      image-open : List L → List Piece
      image-open [] = plain-char
      image-open (y ∷ ys) = scan f (just '[') (opener true true x (y ∷ []) ys ∷ stack) ys

      bracket : List Piece
      bracket = choose xs
        where
        footnote : Maybe (List L × L × List L) → List Piece
        footnote (just (name@(_ ∷ _) , close , rest)) = choose′ (any whitespace name)
          where
          choose′ : Bool → List Piece
          choose′ true = scan f (just '[') (opener false true x [] xs ∷ stack) xs
          choose′ false =
            emit (footnote-reference (span (at x) (at close)) (chars name)) (just ']') rest
        footnote _ = scan f (just '[') (opener false true x [] xs ∷ stack) xs
        choose : List L → List Piece
        choose (y ∷ ys) with gfm ∧ is '^' y
        ... | true = footnote (find-char ']' ys)
        ... | false = scan f (just '[') (opener false true x [] xs ∷ stack) xs
        choose [] = scan f (just '[') (opener false true x [] xs ∷ stack) xs

      close-bracket : List Piece
      close-bracket = resolve (nearest-opener [] stack)
        where
        literal-close : List Piece → List Piece
        literal-close below = scan f (just ']') (literal-of x ∷ below) xs
        resolve : Maybe Found → List Piece
        resolve nothing = literal-close stack
        resolve (just (above , image? , false , o , os , after , below)) =
          literal-close (reverse above ++ literal-run o os ∷ below)
        resolve (just (above , image? , true , o , os , after , below)) =
          inline (target xs)
          where
          raw : List L
          raw = take (length after ∸ suc (length xs)) after
          content : List (Inline P)
          content = to-inlines (emphasize above)
          made : Span P → List Char → Maybe (List Char) → Inline P
          made s d t = if image? then image s d t (plain content) else link s d t content
          below′ : List Piece
          below′ = if image? then below else deactivate below
          make : Span P → List Char → Maybe (List Char) → Maybe Char → List L → List Piece
          make s d t p rest = scan f p (node (made s d t) ∷ below′) rest
          no-link : List Piece
          no-link = literal-close (reverse above ++ literal-run o os ∷ below)
          shortcut : List Piece
          shortcut = from (lookup (label (chars raw)) references)
            where
            from : Maybe (List Char × Maybe (List Char)) → List Piece
            from (just (d , t)) = make (span (at o) (at x)) d t (just ']') xs
            from nothing = no-link
          full : Maybe (List L × L × List L) → List Piece
          full (just (name , close , rest)) =
            from (lookup (label (chars (if any (λ y → not (whitespace y)) name then name else raw))) references)
            where
            from : Maybe (List Char × Maybe (List Char)) → List Piece
            from (just (d , t)) = make (span (at o) (at close)) d t (just ']') rest
            from nothing = no-link
          full nothing = shortcut
          inline : Maybe Target → List Piece
          inline (just (d , t , close , rest)) = make (span (at o) (at close)) d t (just ')') rest
          inline nothing = full (link-label xs)

      angle-bracket : List Piece
      angle-bracket = autolink (find-char '>' xs)
        where
        html-or-literal : List Piece
        html-or-literal = from (raw-html xs)
          where
          from : Maybe (List L) → List Piece
          from (just rest) =
            emit (html (span (at x) (at (last-of x consumed))) (chars (x ∷ consumed))) (just '>') rest
            where
            consumed : List L
            consumed = take (length xs ∸ length rest) xs
          from nothing = plain-char
        valid : List L → Bool
        valid inside = not (any (λ y → whitespace y ∨ is '<' y ∨ control y) inside)
        autolink : Maybe (List L × L × List L) → List Piece
        autolink (just (inside@(first ∷ others) , close , rest)) =
          choose (valid inside) (autolink-target (chars inside))
          where
          choose : Bool → Maybe (List Char) → List Piece
          choose true (just url) =
            emit (link (span (at x) (at close)) url nothing
                   (text (span-of first others) (chars inside) ∷ [])) (just '>') rest
          choose _ _ = html-or-literal
        autolink _ = html-or-literal

      entity : List Piece
      entity = from (reference (chars xs))
        where
        from : Maybe (List Char × List Char) → List Piece
        from (just (value , rest-chars)) =
          scan f (just ';') (literal (at x) (at (last-of x consumed)) value ∷ stack) rest
          where
          used : ℕ
          used = length xs ∸ length rest-chars
          consumed : List L
          consumed = take used xs
          rest : List L
          rest = drop used xs
        from nothing = plain-char

      extended : List Piece
      extended = choose (url-run (x ∷ xs))
        where
        choose : List L × List L → List Piece
        choose ([] , _) = plain-char
        choose (url@(first ∷ others) , rest) =
          emit (link (span-of first others)
                 (if starts-with www url then http ++ chars url else chars url) nothing
                 (text (span-of first others) (chars url) ∷ []))
               (just (char (last-of first others))) rest

      -- Two or more spaces before a line ending make a hard break; fewer
      -- are removed.
      spaces : List Piece
      spaces = choose (span-while (is ' ') (x ∷ xs))
        where
        choose : List L × List L → List Piece
        choose (run′ , (y ∷ ys)) with is '\n' y | 2 ≤ᵇ length run′
        ... | true | true = emit (hard-break (span (at x) (at y))) (just '\n') ys
        ... | true | false = scan f (just '\n') (literal-of y ∷ stack) ys
        ... | false | _ =
          scan f (just ' ') (literal-run x (drop 1 run′) ∷ stack) (drop (length run′ ∸ 1) xs)
        choose (run′ , []) = stack

      dispatch : Start → List Piece
      dispatch escape-start = escape xs
      dispatch code-start = code-span
      dispatch delimiter-start = delimiter
      dispatch image-start = image-open xs
      dispatch bracket-start = bracket
      dispatch close-start = close-bracket
      dispatch angle-start = angle-bracket
      dispatch entity-start = entity
      dispatch url-start = extended
      dispatch email-start = bare-email (email-run (x ∷ xs))
        where
        bare-email : Maybe (List L × List L) → List Piece
        bare-email (just (address@(first ∷ others) , rest)) =
          emit (link (span-of first others) (mailto ++ chars address) nothing
                 (text (span-of first others) (chars address) ∷ []))
               (just (char (last-of first others))) rest
        bare-email _ = plain-char
      dispatch space-start = spaces
      dispatch plain-start = plain-char

    -- The inline content of a paragraph, heading or table cell.
    inlines-with : List L → List (Inline P)
    inlines-with xs = to-inlines (emphasize (reverse (scan (suc (length xs)) nothing [] xs)))
