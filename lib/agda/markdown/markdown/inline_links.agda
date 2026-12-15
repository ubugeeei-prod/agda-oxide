{-# OPTIONS --safe --without-K #-}

module markdown.inline_links where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import prelude.char using (_==ᶜ_; is-alphanumeric; is-alpha; primCharToNat)
open import prelude.list using (List; []; _∷_; _++_; length; all; any)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _∸_; _==ℕ_; _≤ᵇ_; _<ᵇ_)
open import markdown.options using (Reference)
open import markdown.position using (Located; chars)
open import markdown.lines using
  ( is; blank; drop-while; starts-with; head-is; take; drop; last-of
  )
open import markdown.text using (unescape; label)

module _ {P : Set} where

  private
    L : Set
    L = Located P

    open Located using (char; at)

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

  whitespace : L → Bool
  whitespace y = blank y ∨ is '\n' y

  control : L → Bool
  control y = primCharToNat (char y) ≤ᵇ 32

  Target : Set
  Target = List Char × Maybe (List Char) × L × List L

  private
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
    from-destination : List Char → List L → Maybe Definition
    from-destination name [] = nothing
    from-destination name (z ∷ zs) with is '<' z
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
    ... | true = from-destination name (line-space zs)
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

  private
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

  -- Raw HTML after `<`: the rest after the tag, comment or declaration.
  html-after : List L → Maybe (List L)
  html-after [] = nothing
  html-after (y ∷ ys) with is '/' y | is '!' y | is '?' y | is-alpha (char y)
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
