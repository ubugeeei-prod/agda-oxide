{-# OPTIONS --safe --without-K #-}

-- Inline parsing: CommonMark's backslash escapes, code spans, emphasis and
-- strong emphasis, links, images, autolinks and hard line breaks, with the
-- GFM strikethrough, extended autolinks and footnote references.
--
-- Emphasis uses a simplified delimiter rule. An opening run of one, two or
-- three `*` or `_` must be followed by a non-blank character, and it closes
-- at the next run of exactly the same length that follows a non-blank
-- character; `_` does not open or close inside a word. CommonMark's full
-- delimiter stack, link reference definitions, entity references and raw
-- HTML are not implemented: their characters stay literal text, which the
-- renderer escapes.
--
-- The parser takes fuel, one more than the number of characters. Every
-- step consumes at least one character and nested content is shorter than
-- what contains it, so the fuel never runs out; if it did, the remaining
-- characters would become text.
module markdown.inline where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import prelude.char using (_==ᶜ_; is-alphanumeric; is-alpha; is-punctuation; is-blank; is-digit)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; map; all; any)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_; _==ℕ_; _≤ᵇ_)
open import markdown.position using (Located; located; Span; span; chars)
open import markdown.tree using (Inline; text; emphasis; strong; delete; inline-code; hard-break; link; image; footnote-reference)
open import markdown.lines using (is; blank; span-while; drop-while; starts-with; head-is; count; take; drop; last-of; span-of; trim)

module _ {P : Set} where

  private
    L : Set
    L = Located P

  ----------------------------------------------------------------------
  -- Pending text

  -- Literal characters collected since the last node, newest first, with
  -- the positions of the first and the last.
  data Pending : Set where
    none : Pending
    some : P → P → List Char → Pending

  flush : Pending → List (Inline P) → List (Inline P)
  flush none out = out
  flush (some a b cs) out = text (span a b) (reverse cs) ∷ out

  -- Add one character, attributed to the characters from `a` to `b`.
  add : Pending → P → P → Char → Pending
  add none a b c = some a b (c ∷ [])
  add (some a _ cs) _ b c = some a b (c ∷ cs)

  add-all : Pending → List L → Pending
  add-all p [] = p
  add-all p (x ∷ xs) =
    add-all (add p (Located.at x) (Located.at x) (Located.char x)) xs

  ----------------------------------------------------------------------
  -- Searching for closing delimiters

  -- A run of exactly `k` copies of `c` at the start of the characters.
  exact-run : Char → ℕ → List L → Bool
  exact-run c k xs =
    (length (take k xs) ==ℕ k) ∧ all (is c) (take k xs) ∧
    not (head-is c (drop k xs))

  private
    found-inside : L → Maybe (List L × L × List L) → Maybe (List L × L × List L)
    found-inside x nothing = nothing
    found-inside x (just (ys , c , zs)) = just (x ∷ ys , c , zs)

    previous-ok : Char → Bool → Maybe Char → Bool
    previous-ok c flank nothing = not flank
    previous-ok c flank (just p) =
      not (p ==ᶜ c) ∧ (not flank ∨ not (is-blank p))

  -- The characters before the first run of exactly `k` copies of `c`, the
  -- last character of that run, and the characters after it. With `flank`
  -- the run must follow a non-blank character.
  find-run : Char → ℕ → Bool → Maybe Char → List L → Maybe (List L × L × List L)
  find-run c k flank prev [] = nothing
  find-run c k flank prev (x ∷ xs)
    with is c x ∧ previous-ok c flank prev ∧ exact-run c (k ∸ 1) xs
  ... | true = just ([] , last-of x (take (k ∸ 1) xs) , drop (k ∸ 1) xs)
  ... | false = found-inside x (find-run c k flank (just (Located.char x)) xs)

  -- The characters up to the `]` that closes an open `[`, that bracket,
  -- and the rest. Escaped brackets do not count.
  find-bracket : ℕ → List L → Maybe (List L × L × List L)
  bracket-step : ℕ → L → List L → Bool → Bool → Bool → Bool →
    Maybe (List L × L × List L)

  find-bracket depth [] = nothing
  find-bracket depth (x ∷ rest) =
    bracket-step depth x rest (is '\\' x) (is '[' x) (is ']' x) (depth ==ℕ 0)

  bracket-step depth x [] true _ _ _ = nothing
  bracket-step depth x (y ∷ ys) true _ _ _ =
    found-inside x (found-inside y (find-bracket depth ys))
  bracket-step depth x rest false true _ _ =
    found-inside x (find-bracket (suc depth) rest)
  bracket-step depth x rest false false true true = just ([] , x , rest)
  bracket-step depth x rest false false true false =
    found-inside x (find-bracket (depth ∸ 1) rest)
  bracket-step depth x rest false false false _ =
    found-inside x (find-bracket depth rest)

  -- The characters up to the first `c`, that character, and the rest.
  find-char : Char → List L → Maybe (List L × L × List L)
  find-char c [] = nothing
  find-char c (x ∷ xs) with is c x
  ... | true = just ([] , x , xs)
  ... | false = found-inside x (find-char c xs)

  ----------------------------------------------------------------------
  -- Link destinations and autolinks

  -- `(destination)` right after a link's text: the destination and the
  -- closing parenthesis. A title after the destination is skipped.
  destination : List L → Maybe (List Char × L × List L)
  destination [] = nothing
  destination (x ∷ xs) =
    if is '(' x then from (find-char ')' xs) else nothing
    where
    unwrap : List Char → List Char
    unwrap ('<' ∷ cs) = strip cs
      where
      strip : List Char → List Char
      strip [] = []
      strip ('>' ∷ []) = []
      strip (d ∷ ds) = d ∷ strip ds
    unwrap cs = cs
    from : Maybe (List L × L × List L) → Maybe (List Char × L × List L)
    from nothing = nothing
    from (just (inside , close , rest)) =
      just (unwrap (chars (fst (span-while (λ y → not (blank y)) (trim inside))))
           , close , rest)
      where
      fst : List L × List L → List L
      fst (a , _) = a

  scheme-char : Char → Bool
  scheme-char c = is-alphanumeric c ∨ (c ==ᶜ '+') ∨ (c ==ᶜ '.') ∨ (c ==ᶜ '-')

  -- `scheme:rest` with a scheme of 2 to 32 characters that starts with a
  -- letter.
  absolute-uri : List Char → Bool
  absolute-uri [] = false
  absolute-uri (c ∷ cs) = is-alpha c ∧ scheme 1 cs
    where
    scheme : ℕ → List Char → Bool
    scheme n [] = false
    scheme n (d ∷ ds) with d ==ᶜ ':'
    ... | true = (2 ≤ᵇ n) ∧ (n ≤ᵇ 32)
    ... | false = scheme-char d ∧ scheme (suc n) ds

  email : List Char → Bool
  email cs = any (_==ᶜ '@') cs ∧ not (any (_==ᶜ ':') cs)

  autolink-target : List Char → Maybe (List Char)
  autolink-target cs =
    if absolute-uri cs then just cs
    else if email cs then just ('m' ∷ 'a' ∷ 'i' ∷ 'l' ∷ 't' ∷ 'o' ∷ ':' ∷ cs)
    else nothing

  -- The characters of a GFM extended autolink: up to a blank or `<`, then
  -- without trailing punctuation.
  url-run : List L → List L × List L
  url-run xs = trail (span-while (λ y → not (blank y ∨ is '<' y)) xs)
    where
    trailing : L → Bool
    trailing y =
      is '?' y ∨ is '!' y ∨ is '.' y ∨ is ',' y ∨ is ':' y ∨ is '*' y ∨
      is '_' y ∨ is '~' y ∨ is ')' y
    trail : List L × List L → List L × List L
    trail (url , rest) = split (reverse url) rest
      where
      split : List L → List L → List L × List L
      split [] rest = [] , rest
      split (y ∷ ys) rest with trailing y
      ... | true = split ys (y ∷ rest)
      ... | false = reverse (y ∷ ys) , rest

  http : List Char
  http = 'h' ∷ 't' ∷ 't' ∷ 'p' ∷ ':' ∷ '/' ∷ '/' ∷ []

  https : List Char
  https = 'h' ∷ 't' ∷ 't' ∷ 'p' ∷ 's' ∷ ':' ∷ '/' ∷ '/' ∷ []

  www : List Char
  www = 'w' ∷ 'w' ∷ 'w' ∷ '.' ∷ []

  word-start : Maybe Char → Bool
  word-start nothing = true
  word-start (just c) = not (is-alphanumeric c)

  ----------------------------------------------------------------------
  -- Code spans

  code-content : List Char → List Char
  code-content cs = strip (map newline cs)
    where
    newline : Char → Char
    newline c = if c ==ᶜ '\n' then ' ' else c
    spaced : List Char → Bool
    spaced [] = false
    spaced (c ∷ cs) = (c ==ᶜ ' ') ∧ ends cs ∧ not (all (_==ᶜ ' ') cs)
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

  ----------------------------------------------------------------------
  -- The parser

  -- Emit a node after the pending text and continue after it.
  emit-then : Pending → Inline P → List (Inline P) → List (Inline P)
  emit-then pending node rest = flush pending (node ∷ rest)

  parse : ℕ → Maybe Char → Pending → List L → List (Inline P)

  private
    -- The node for an emphasis run of length 1, 2 or 3.
    emphasize : ℕ → Span P → List (Inline P) → Inline P
    emphasize 1 s xs = emphasis s xs
    emphasize 2 s xs = strong s xs
    emphasize _ s xs = emphasis s (strong s xs ∷ [])

    -- Fall back to the literal characters of a run.
    literal : ℕ → Maybe Char → Pending → List L → List L → List (Inline P)
    literal f prev pending run rest =
      parse f (last-char prev run) (add-all pending run) rest
      where
      last-char : Maybe Char → List L → Maybe Char
      last-char p [] = p
      last-char p (y ∷ ys) = last-char (just (Located.char y)) ys

    delimited : ℕ → Maybe Char → Pending → L → List L →
      Char → ℕ → Bool → (Span P → List L → Inline P) → List (Inline P)
    delimited f prev pending x xs c k flank make =
      choose (find-run c k flank (just c) (drop (k ∸ 1) xs))
      where
      run : List L
      run = x ∷ take (k ∸ 1) xs
      after : List L
      after = drop (k ∸ 1) xs
      closes : List L → Bool
      closes rest =
        if c ==ᶜ '_' then not (any (λ y → is-alphanumeric (Located.char y)) (take 1 rest))
        else true
      choose : Maybe (List L × L × List L) → List (Inline P)
      choose (just (inside@(_ ∷ _) , close , rest)) with closes rest
      ... | true =
        emit-then pending
          (make (span (Located.at x) (Located.at close)) inside)
          (parse f (just c) none rest)
      ... | false = literal f prev pending run after
      choose _ = literal f prev pending run after

    -- What the next character may start. The branches are constructors,
    -- so selecting one evaluates no parse.
    data Start : Set where
      escape-start code-start emphasis-start strike-start image-start
        bracket-start autolink-start url-start space-start plain-start : Start

    start-of : Maybe Char → L → List L → Start
    start-of prev x xs =
      if is '\\' x then escape-start
      else if is '`' x then code-start
      else if is '*' x ∨ is '_' x then emphasis-start
      else if is '~' x then strike-start
      else if is '!' x ∧ head-is '[' xs then image-start
      else if is '[' x then bracket-start
      else if is '<' x then autolink-start
      else if word-start prev ∧
              (starts-with http (x ∷ xs) ∨ starts-with https (x ∷ xs) ∨
               starts-with www (x ∷ xs))
      then url-start
      else if is ' ' x then space-start
      else plain-start

    step : ℕ → Maybe Char → Pending → L → List L → List (Inline P)
    step f prev pending x xs = dispatch (start-of prev x xs)
      where
      plain : List (Inline P)
      backslash : List L → List (Inline P)
      code-span : List (Inline P)
      emphasis-run : List (Inline P)
      strike : List (Inline P)
      bracket : List (Inline P)
      image-run : List L → List (Inline P)
      autolink : List (Inline P)
      extended : List (Inline P)
      spaces : List (Inline P)

      dispatch : Start → List (Inline P)
      dispatch escape-start = backslash xs
      dispatch code-start = code-span
      dispatch emphasis-start = emphasis-run
      dispatch strike-start = strike
      dispatch image-start = image-run xs
      dispatch bracket-start = bracket
      dispatch autolink-start = autolink
      dispatch url-start = extended
      dispatch space-start = spaces
      dispatch plain-start = plain

      plain = parse f (just (Located.char x))
        (add pending (Located.at x) (Located.at x) (Located.char x)) xs

      backslash [] = plain
      backslash (y ∷ ys) with is '\n' y | is-punctuation (Located.char y)
      ... | true | _ =
        emit-then pending (hard-break (span (Located.at x) (Located.at y)))
          (parse f (just '\n') none ys)
      ... | false | true =
        parse f (just (Located.char y))
          (add pending (Located.at x) (Located.at y) (Located.char y)) ys
      ... | false | false = plain

      code-span = choose (find-run '`' k false (just '`') (drop (k ∸ 1) xs))
        where
        k : ℕ
        k = suc (count '`' xs)
        choose : Maybe (List L × L × List L) → List (Inline P)
        choose (just (inside , close , rest)) =
          emit-then pending
            (inline-code (span (Located.at x) (Located.at close))
              (code-content (chars inside)))
            (parse f (just '`') none rest)
        choose nothing =
          literal f prev pending (x ∷ take (k ∸ 1) xs) (drop (k ∸ 1) xs)

      emphasis-run = choose ((k ≤ᵇ 3) ∧ opens)
        where
        k : ℕ
        k = suc (count (Located.char x) xs)
        next-ok : List L → Bool
        next-ok [] = false
        next-ok (y ∷ _) = not (blank y) ∧ not (is '\n' y)
        opens : Bool
        opens =
          next-ok (drop (k ∸ 1) xs) ∧
          (not (is '_' x) ∨ word-start prev)
        choose : Bool → List (Inline P)
        choose true =
          delimited f prev pending x xs (Located.char x) k true
            (λ s inside → emphasize k s (parse f nothing none inside))
        choose false =
          literal f prev pending (x ∷ take (k ∸ 1) xs) (drop (k ∸ 1) xs)

      strike = choose (k ≤ᵇ 2)
        where
        k : ℕ
        k = suc (count '~' xs)
        choose : Bool → List (Inline P)
        choose true =
          delimited f prev pending x xs '~' k true
            (λ s inside → delete s (parse f nothing none inside))
        choose false =
          literal f prev pending (x ∷ take (k ∸ 1) xs) (drop (k ∸ 1) xs)

      -- `[text](destination)`, or a footnote reference `[^label]`.
      bracket = footnote-or-link xs
        where
        as-link : Maybe (List L × L × List L) → List (Inline P)
        as-link (just (inside , _ , rest)) = target (destination rest)
          where
          target : Maybe (List Char × L × List L) → List (Inline P)
          target (just (url , close , after)) =
            emit-then pending
              (link (span (Located.at x) (Located.at close)) url
                (parse f nothing none inside))
              (parse f (just ')') none after)
          target nothing = plain
        as-link nothing = plain
        footnote : Maybe (List L × L × List L) → List (Inline P)
        footnote (just (label@(_ ∷ _) , close , rest)) with any blank label
        ... | true = plain
        ... | false =
          emit-then pending
            (footnote-reference (span (Located.at x) (Located.at close))
              (chars label))
            (parse f (just ']') none rest)
        footnote _ = plain
        footnote-or-link : List L → List (Inline P)
        footnote-or-link (y ∷ ys) with is '^' y
        ... | true = footnote (find-char ']' ys)
        ... | false = as-link (find-bracket 0 (y ∷ ys))
        footnote-or-link [] = plain

      image-run [] = plain
      image-run (_ ∷ ys) = as-image (find-bracket 0 ys)
        where
        as-image : Maybe (List L × L × List L) → List (Inline P)
        as-image (just (inside , _ , rest)) = target (destination rest)
          where
          target : Maybe (List Char × L × List L) → List (Inline P)
          target (just (url , close , after)) =
            emit-then pending
              (image (span (Located.at x) (Located.at close)) url (chars inside))
              (parse f (just ')') none after)
          target nothing = plain
        as-image nothing = plain

      autolink = choose (find-char '>' xs)
        where
        valid : List L → Bool
        valid inside = not (any (λ y → blank y ∨ is '<' y ∨ is '\n' y) inside)
        choose : Maybe (List L × L × List L) → List (Inline P)
        choose (just (inside@(first ∷ others) , close , rest)) =
          checked (valid inside)
          where
          target : Maybe (List Char) → List (Inline P)
          target (just url) =
            emit-then pending
              (link (span (Located.at x) (Located.at close)) url
                (text (span-of first others) (chars inside) ∷ []))
              (parse f (just '>') none rest)
          target nothing = plain
          checked : Bool → List (Inline P)
          checked true = target (autolink-target (chars inside))
          checked false = plain
        choose _ = plain

      extended = choose (url-run (x ∷ xs))
        where
        choose : List L × List L → List (Inline P)
        choose ([] , _) = plain
        choose (url@(first ∷ others) , rest) =
          emit-then pending
            (link (span-of first others)
              (if starts-with www url then http ++ chars url else chars url)
              (text (span-of first others) (chars url) ∷ []))
            (parse f nothing none rest)

      -- Two or more spaces before a line ending make a hard break; fewer
      -- are removed.
      spaces = choose (span-while (is ' ') (x ∷ xs))
        where
        choose : List L × List L → List (Inline P)
        choose (run , (y ∷ ys)) with is '\n' y | 2 ≤ᵇ length run
        ... | true | true =
          emit-then pending (hard-break (span (Located.at x) (Located.at y)))
            (parse f (just '\n') none ys)
        ... | true | false =
          parse f (just '\n') (add pending (Located.at y) (Located.at y) '\n') ys
        ... | false | _ = literal f prev pending run (y ∷ ys)
        choose (run , []) = flush pending []

  parse zero prev pending xs = flush (add-all pending xs) []
  parse (suc f) prev pending [] = flush pending []
  parse (suc f) prev pending (x ∷ xs) = step f prev pending x xs

  -- The inline content of a paragraph, heading or table cell.
  inlines : List L → List (Inline P)
  inlines xs = parse (suc (length xs)) nothing none xs
