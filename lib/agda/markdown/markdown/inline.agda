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
open import prelude.char using (_==ᶜ_; is-alphanumeric; is-punctuation)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; map; all; any)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _∸_; _≤ᵇ_; _<ᵇ_)
open import markdown.options using (Options; Reference)
open import markdown.position using (Located; Span; span; chars)
open import markdown.tree using
  ( Inline; text; emphasis; strong; delete; inline-code; hard-break; link; image
  ; footnote-reference; html
  )
open import markdown.lines using
  ( is; span-while; starts-with; head-is; count; take; drop; last-of; span-of
  )
open import markdown.text using (unicode-space; unicode-punctuation; reference; label)
open import markdown.inline_emphasis public using
  (Piece; node; literal; run; opener; literal-of; to-inlines; process; emphasize)
open import markdown.inline_links public using
  (find-run; find-run-at; find-char; find-char-at; after-text; after-text-at; definition; html-after)
open import markdown.inline_emphasis using (literal-run)
open import markdown.inline_links using
  (whitespace; control; Target; target; link-label; mailto; autolink-target)

module _ {P : Set} where

  private
    Pieces : Set
    Pieces = List (Piece {P})

    L : Set
    L = Located P

    open Located using (char; at)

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

    deactivate : Pieces → Pieces
    deactivate [] = []
    deactivate (opener false _ x xs after ∷ ps) = opener false false x xs after ∷ deactivate ps
    deactivate (p ∷ ps) = p ∷ deactivate ps

    -- The nearest opener: the pieces above it in document order, its
    -- fields, and the pieces below.
    Found : Set
    Found = Pieces × Bool × Bool × L × List L × List L × Pieces

    nearest-opener : Pieces → Pieces → Maybe Found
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

    scan : ℕ → Maybe Char → Pieces → List L → Pieces
    scan zero prev stack xs = literal-runs xs stack
      where
      literal-runs : List L → Pieces → Pieces
      literal-runs [] ps = ps
      literal-runs (y ∷ ys) ps = literal-runs ys (literal-of y ∷ ps)
    scan (suc f) prev stack [] = stack
    scan (suc f) prev stack (x ∷ xs) = dispatch (start-of prev x xs)
      where
      plain-char : Pieces
      plain-char = scan f (just (char x)) (literal-of x ∷ stack) xs

      emit : Inline P → Maybe Char → List L → Pieces
      emit n p rest = scan f p (node n ∷ stack) rest

      escape : List L → Pieces
      escape [] = plain-char
      escape (y ∷ ys) with is '\n' y | is-punctuation (char y)
      ... | true | _ = emit (hard-break (span (at x) (at y))) (just '\n') ys
      ... | false | true =
        scan f (just (char y)) (literal (at x) (at y) (char y ∷ []) ∷ stack) ys
      ... | false | false = plain-char

      code-span : Pieces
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
        choose : Maybe (List L × L × List L) → Pieces
        choose (just (inside , close , rest)) =
          emit (inline-code (span (at x) (at close)) (content (chars inside))) (just '`') rest
        choose nothing =
          scan f (just '`') (literal-run x (take (k ∸ 1) xs) ∷ stack) (drop (k ∸ 1) xs)

      delimiter : Pieces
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
        choose : Bool → Pieces
        choose true = scan f (just c) (literal-run x (take (k ∸ 1) xs) ∷ stack) rest
        choose false = scan f (just c) (run c k opens closes x (take (k ∸ 1) xs) ∷ stack) rest

      image-open : List L → Pieces
      image-open [] = plain-char
      image-open (y ∷ ys) = scan f (just '[') (opener true true x (y ∷ []) ys ∷ stack) ys

      bracket : Pieces
      bracket = choose xs
        where
        footnote : Maybe (List L × L × List L) → Pieces
        footnote (just (name@(_ ∷ _) , close , rest)) = choose′ (any whitespace name)
          where
          choose′ : Bool → Pieces
          choose′ true = scan f (just '[') (opener false true x [] xs ∷ stack) xs
          choose′ false =
            emit (footnote-reference (span (at x) (at close)) (chars name)) (just ']') rest
        footnote _ = scan f (just '[') (opener false true x [] xs ∷ stack) xs
        choose : List L → Pieces
        choose (y ∷ ys) with gfm ∧ is '^' y
        ... | true = footnote (find-char ']' ys)
        ... | false = scan f (just '[') (opener false true x [] xs ∷ stack) xs
        choose [] = scan f (just '[') (opener false true x [] xs ∷ stack) xs

      close-bracket : Pieces
      close-bracket = resolve (nearest-opener [] stack)
        where
        literal-close : Pieces → Pieces
        literal-close below = scan f (just ']') (literal-of x ∷ below) xs
        resolve : Maybe Found → Pieces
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
          below′ : Pieces
          below′ = if image? then below else deactivate below
          make : Span P → List Char → Maybe (List Char) → Maybe Char → List L → Pieces
          make s d t p rest = scan f p (node (made s d t) ∷ below′) rest
          no-link : Pieces
          no-link = literal-close (reverse above ++ literal-run o os ∷ below)
          shortcut : Pieces
          shortcut = from (lookup (label (chars raw)) references)
            where
            from : Maybe (List Char × Maybe (List Char)) → Pieces
            from (just (d , t)) = make (span (at o) (at x)) d t (just ']') xs
            from nothing = no-link
          full : Maybe (List L × L × List L) → Pieces
          full (just (name , close , rest)) =
            from (lookup (label (chars (if any (λ y → not (whitespace y)) name then name else raw))) references)
            where
            from : Maybe (List Char × Maybe (List Char)) → Pieces
            from (just (d , t)) = make (span (at o) (at close)) d t (just ']') rest
            from nothing = no-link
          full nothing = shortcut
          inline : Maybe (Target {P}) → Pieces
          inline (just (d , t , close , rest)) = make (span (at o) (at close)) d t (just ')') rest
          inline nothing = full (link-label xs)

      angle-bracket : Pieces
      angle-bracket = autolink (find-char '>' xs)
        where
        html-or-literal : Pieces
        html-or-literal = from (html-after xs)
          where
          from : Maybe (List L) → Pieces
          from (just rest) =
            emit (html (span (at x) (at (last-of x consumed))) (chars (x ∷ consumed))) (just '>') rest
            where
            consumed : List L
            consumed = take (length xs ∸ length rest) xs
          from nothing = plain-char
        valid : List L → Bool
        valid inside = not (any (λ y → whitespace y ∨ is '<' y ∨ control y) inside)
        autolink : Maybe (List L × L × List L) → Pieces
        autolink (just (inside@(first ∷ others) , close , rest)) =
          choose (valid inside) (autolink-target {P} (chars inside))
          where
          choose : Bool → Maybe (List Char) → Pieces
          choose true (just url) =
            emit (link (span (at x) (at close)) url nothing
                   (text (span-of first others) (chars inside) ∷ [])) (just '>') rest
          choose _ _ = html-or-literal
        autolink _ = html-or-literal

      entity : Pieces
      entity = from (reference (chars xs))
        where
        from : Maybe (List Char × List Char) → Pieces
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

      extended : Pieces
      extended = choose (url-run (x ∷ xs))
        where
        choose : List L × List L → Pieces
        choose ([] , _) = plain-char
        choose (url@(first ∷ others) , rest) =
          emit (link (span-of first others)
                 (if starts-with www url then http ++ chars url else chars url) nothing
                 (text (span-of first others) (chars url) ∷ []))
               (just (char (last-of first others))) rest

      -- Two or more spaces before a line ending make a hard break; fewer
      -- are removed.
      spaces : Pieces
      spaces = choose (span-while (is ' ') (x ∷ xs))
        where
        choose : List L × List L → Pieces
        choose (run′ , (y ∷ ys)) with is '\n' y | 2 ≤ᵇ length run′
        ... | true | true = emit (hard-break (span (at x) (at y))) (just '\n') ys
        ... | true | false = scan f (just '\n') (literal-of y ∷ stack) ys
        ... | false | _ =
          scan f (just ' ') (literal-run x (drop 1 run′) ∷ stack) (drop (length run′ ∸ 1) xs)
        choose (run′ , []) = stack

      dispatch : Start → Pieces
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
        bare-email : Maybe (List L × List L) → Pieces
        bare-email (just (address@(first ∷ others) , rest)) =
          emit (link (span-of first others) (mailto {P} ++ chars address) nothing
                 (text (span-of first others) (chars address) ∷ []))
               (just (char (last-of first others))) rest
        bare-email _ = plain-char
      dispatch space-start = spaces
      dispatch plain-start = plain-char

    -- The inline content of a paragraph, heading or table cell.
    inlines-with : List L → List (Inline P)
    inlines-with xs = to-inlines (emphasize (reverse (scan (suc (length xs)) nothing [] xs)))
