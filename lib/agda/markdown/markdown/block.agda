{-# OPTIONS --safe --without-K #-}

-- Block parsing: a state machine that reads one line at a time.
--
-- It recognizes ATX and setext headings, thematic breaks, fenced and
-- indented code, HTML blocks, block quotes, bullet and ordered lists, link
-- reference definitions and paragraphs, and with GFM also task items,
-- tables and footnote definitions. Block quotes and list items take lazy
-- continuation lines when their last line is paragraph text. A tab counts
-- as four columns wherever it occurs in indentation.
--
-- Container contents are parsed again as blocks. The fuel bounds that
-- nesting; the caller passes one more than the number of characters, and
-- every level strips at least one character from each of its lines.
module markdown.block where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import prelude.list using
  ( List; []; _∷_; _++_; reverse; length; map; all; any; concat-map
  )
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _+_; _==ℕ_; _≤ᵇ_; _<ᵇ_)
open import markdown.position using (Located; span; chars)
open import markdown.tree using
  ( Inline; Block; Item; item; Align; align-none; align-left; align-center; align-right
  ; List-kind; bullet; ordered; paragraph; heading; thematic-break; blockquote; list
  ; code; table; footnote-definition; html-block; definition
  )
open import markdown.lines using
  ( Line; line; is; blank; indentation; unindent; trim-start; trim-end; trim
  ; is-blank-line; last-of; span-of; head-is
  )
open import markdown.inline using (inlines-with) renaming (definition to reference-definition)
open import markdown.options using (Options; Reference)
open import markdown.block_markers public using
  ( atx; thematic; fence; closes-fence; marker; same-kind; footnote-label; html-start
  ; html-end
  )

module _ {P : Set} (opts : Options) (references : List Reference) where

  private
    L : Set
    L = Located P

    gfm : Bool
    gfm = Options.gfm opts

    inlines : List L → List (Inline P)
    inlines = inlines-with opts references

  content : Line P → List L
  content = Line.content

  -- The characters of a line after at most three columns of indentation,
  -- when it has fewer than four.
  shallow : Line P → Maybe (List L)
  shallow l =
    if indentation (content l) <ᵇ 4 then just (unindent 3 (content l))
    else nothing

  ----------------------------------------------------------------------
  -- Tables

  -- The cells of a table row, split at unescaped pipes, without the
  -- optional leading and trailing pipes, each trimmed.
  cells : List L → List (List L)
  cells xs = map trim (outer (trim xs))
    where
    split : List L → List L → List (List L)
    split-step : List L → L → List L → Bool → Bool → List (List L)
    split acc [] = reverse acc ∷ []
    split acc (y ∷ rest) =
      split-step acc y rest (is '\\' y ∧ head-is '|' rest) (is '|' y)
    split-step acc y (z ∷ ys) true _ = split (z ∷ acc) ys
    split-step acc y [] true _ = reverse (y ∷ acc) ∷ []
    split-step acc y rest false true = reverse acc ∷ split [] rest
    split-step acc y rest false false = split (y ∷ acc) rest
    drop-last-empty : List (List L) → List (List L)
    drop-last-empty [] = []
    drop-last-empty ([] ∷ []) = []
    drop-last-empty (c ∷ cs) = c ∷ drop-last-empty cs
    outer : List L → List (List L)
    outer [] = []
    outer (y ∷ ys) =
      drop-last-empty (if is '|' y then split [] ys else split [] (y ∷ ys))

  delimiter-cell : List L → Maybe Align
  delimiter-cell [] = nothing
  delimiter-cell (x ∷ xs) =
    if all (λ y → is '-' y ∨ is ':' y) (x ∷ xs) ∧ any (is '-') (x ∷ xs)
    then just (align (is ':' x) (ends-colon x xs))
    else nothing
    where
    ends-colon : L → List L → Bool
    ends-colon y ys = is ':' (last-of y ys)
    align : Bool → Bool → Align
    align true true = align-center
    align true false = align-left
    align false true = align-right
    align false false = align-none

  delimiter-row : List L → Maybe (List Align)
  delimiter-row xs =
    if any (is '|') xs ∨ any (is ':') xs then every (cells xs) else nothing
    where
    every : List (List L) → Maybe (List Align)
    every [] = just []
    every (c ∷ cs) = both (delimiter-cell c) (every cs)
      where
      both : Maybe Align → Maybe (List Align) → Maybe (List Align)
      both (just a) (just as) = just (a ∷ as)
      both _ _ = nothing

  -- A row with exactly one cell per column.
  fit : ℕ → List (List L) → List (List L)
  fit zero _ = []
  fit (suc n) [] = [] ∷ fit n []
  fit (suc n) (c ∷ cs) = c ∷ fit n cs

  ----------------------------------------------------------------------
  -- Building blocks from collected lines

  -- The text of paragraph lines: each line without leading blanks, joined
  -- by its line ending, the last one also without trailing blanks.
  joined : List (Line P) → List L
  joined [] = []
  joined (line cs _ ∷ []) = trim-end (trim-start cs)
  joined (line cs e ∷ l ∷ ls) = trim-start cs ++ newline e ++ joined (l ∷ ls)
    where
    newline : List L → List L
    newline [] = []
    newline (y ∷ ys) = last-of y ys ∷ []

  -- The literal content of code lines: each line followed by '\n'.
  literal : List (Line P) → List Char
  literal = concat-map (λ l → chars (content l) ++ '\n' ∷ [])

  -- The last character of the last non-blank line, or `x`.
  last-char : L → List (Line P) → L
  last-char x [] = x
  last-char x (line cs _ ∷ ls) = last-char (choose (trim-end cs)) ls
    where
    choose : List L → L
    choose [] = x
    choose (y ∷ ys) = last-of y ys

  drop-blank-lines : List (Line P) → List (Line P)
  drop-blank-lines [] = []
  drop-blank-lines (l ∷ ls) with is-blank-line (content l)
  ... | true = drop-blank-lines ls
  ... | false = l ∷ ls

  -- Whether a blank line separates two blocks that an item contains
  -- directly. Blank lines inside a fenced code block or inside a nested
  -- list item, whose lines are indented to its content, do not count.
  spread : List (Line P) → Bool
  spread ls = top false false ls
    where
    top : Bool → Bool → List (Line P) → Bool
    nested : ℕ → Bool → List (Line P) → Bool
    fenced : Char → ℕ → List (Line P) → Bool
    top-line : Bool → Bool → Line P → List (Line P) → List L → Bool
    top seen pending [] = false
    top seen pending (l ∷ ls) with is-blank-line (content l)
    ... | true = top seen seen ls
    ... | false = pending ∨ top-line seen pending l ls (unindent 3 (content l))
    top-line seen pending l ls r = choose (fence opts references r) (marker opts references r)
      where
      choose : Maybe (Char × ℕ × List Char) → Maybe (List-kind × L × ℕ × List L) → Bool
      choose (just (c , k , _)) _ = fenced c k ls
      choose nothing (just (_ , _ , width , after)) =
        nested (indentation (content l) + width + 1) false ls
      choose nothing nothing = top true false ls
    -- `blank`: a blank line has been seen inside the nested item.
    nested w blank [] = false
    nested w blank (l ∷ ls) with is-blank-line (content l) | w ≤ᵇ indentation (content l)
    ... | true | _ = nested w true ls
    ... | false | true = nested w blank ls
    ... | false | false = blank ∨ top-line true false l ls (unindent 3 (content l))
    fenced c k [] = false
    fenced c k (l ∷ ls) with closes-fence opts references c k (unindent 3 (content l))
    ... | true = top true false ls
    ... | false = fenced c k ls

  -- A closed paragraph: its leading link reference definitions, then the
  -- paragraph of the remaining text, if any.
  -- The link reference definitions at the start of a paragraph's text,
  -- and the text after them.
  definitions : List L → List (Block P) × List L
  definitions text = scan-defs (suc (length text)) text
    where
    scan-defs : ℕ → List L → List (Block P) × List L
    found-def : ℕ → List L → Maybe (Reference × L × List L) → List (Block P) × List L
    scan-defs zero cs = [] , cs
    scan-defs (suc f) cs = found-def f cs (reference-definition cs)
    found-def f (first ∷ _) (just ((name , d , t) , last , rest)) =
      add (definition (span (Located.at first) (Located.at last)) name d t) (scan-defs f rest)
      where
      add : Block P → List (Block P) × List L → List (Block P) × List L
      add b (bs , r) = b ∷ bs , r
    found-def f cs _ = [] , cs

  -- A closed paragraph: its leading link reference definitions, then the
  -- paragraph of the remaining text, if any.
  paragraph-blocks : L → List (Line P) → List (Block P)
  paragraph-blocks x ls = from (definitions (joined ls))
    where
    rest-paragraph : List L → List (Block P)
    rest-paragraph [] = []
    rest-paragraph (y ∷ ys) with is-blank-line (y ∷ ys)
    ... | true = []
    ... | false =
      paragraph (span (Located.at y) (Located.at (last-of y ys))) (inlines (y ∷ ys)) ∷ []
    from : List (Block P) × List L → List (Block P)
    from (defs , rest) = defs ++ rest-paragraph rest

  ----------------------------------------------------------------------
  -- The state machine

  -- One list item while it is being collected: its marker, the task box,
  -- and its lines, newest first.
  record Entry : Set where
    constructor entry
    field
      mark : L
      task : Maybe Bool
      lines : List (Line P)

  data Open : Set where
    idle : Open
    -- The first character and the lines, newest first.
    in-paragraph : L → List (Line P) → Open
    -- The first fence character, the fence character and length, the
    -- fence's indentation, the language and the lines, newest first.
    in-fence : L → Char → ℕ → ℕ → List Char → List (Line P) → Open
    in-indented : L → List (Line P) → Open
    in-quote : L → List (Line P) → Open
    -- The kind, the content column, finished items (newest first) and the
    -- current item.
    in-list : List-kind → ℕ → List Entry → Entry → Open
    -- The first character, the alignments, and rows (newest first).
    in-table : L → List Align → List (List (List L)) → L → Open
    in-footnote : L → List Char → List (Line P) → Open
    -- The first character, the kind and the lines, newest first.
    in-html : L → ℕ → List (Line P) → Open

  private
    -- Remove the `>` of a quoted line and one following space.
    strip-quote : List L → List L
    strip-quote [] = []
    strip-quote (x ∷ xs) = if is ' ' x then xs else x ∷ xs

    with-content : Line P → List L → Line P
    with-content (line _ e) cs = line cs e

    -- The task box at the start of an item, and the content after it.
    task-box : List L → Maybe Bool × List L
    task-box (o ∷ m ∷ c ∷ s ∷ rest) =
      if gfm ∧ is '[' o ∧ is ']' c ∧ blank s ∧ (is ' ' m ∨ is 'x' m ∨ is 'X' m)
      then (just (not (is ' ' m)) , rest)
      else (nothing , o ∷ m ∷ c ∷ s ∷ rest)
    task-box xs = (nothing , xs)

  -- A new list item: the content column and the item.
  start-item : ℕ → L → ℕ → List L → Line P → ℕ × Entry
  start-item ind x width after l =
    if is-blank-line after
    then (ind + width + 1 , entry x nothing (with-content l [] ∷ []))
    else if 4 <ᵇ spaces
    then column (ind + width + 1) (unindent 1 after)
    else column (ind + width + spaces) (unindent spaces after)
    where
    spaces : ℕ
    spaces = indentation after
    column : ℕ → List L → ℕ × Entry
    column w cs = choose (task-box cs)
      where
      choose : Maybe Bool × List L → ℕ × Entry
      choose (t , rest) = (w , entry x t (with-content l rest ∷ []))

  blocks : ℕ → List (Line P) → List (Block P)

  private
    go : ℕ → Open → List (Line P) → List (Block P)
    start : ℕ → Line P → List (Line P) → List (Block P)
    close : ℕ → Open → List (Block P)

    -- Close the open block and read the line afresh.
    restart : ℕ → Open → Line P → List (Line P) → List (Block P)
    restart f st l ls = close f st ++ start f l ls

    -- Whether a line starts a block that interrupts a paragraph.
    interrupts : List L → Bool
    interrupts r =
      is-some (atx opts references r) ∨ thematic opts references r ∨
      is-some (fence opts references r) ∨ head-is '>' r ∨
      bullet-item (marker opts references r) ∨ interrupting-html (html-start opts references r)
      where
      is-some : ∀ {A : Set} → Maybe A → Bool
      is-some (just _) = true
      is-some nothing = false
      bullet-item : Maybe (List-kind × L × ℕ × List L) → Bool
      bullet-item (just (bullet _ , _ , _ , after)) = not (is-blank-line after)
      bullet-item (just (ordered n _ , _ , _ , after)) =
        (n ==ℕ 1) ∧ not (is-blank-line after)
      bullet-item nothing = false
      interrupting-html : ℕ → Bool
      interrupting-html zero = false
      interrupting-html (suc k) = k <ᵇ 6

    -- Whether a collected line ends with paragraph text, so that a lazy
    -- line may continue it.
    paragraph-text : List L → Bool
    paragraph-text r = text-at (length r) r
      where
      is-some : ∀ {A : Set} → Maybe A → Bool
      is-some (just _) = true
      is-some nothing = false
      list-text : Maybe (List-kind × L × ℕ × List L) → Bool
      list-text (just (_ , _ , _ , after)) = not (is-blank-line after)
      list-text nothing = true
      text-at : ℕ → List L → Bool
      text-at zero _ = false
      text-at (suc f) [] = false
      text-at (suc f) r@(y ∷ ys) with is-blank-line r | is '>' y | marker opts references r
      ... | true | _ | _ = false
      ... | false | true | _ = text-at f (strip-quote ys)
      ... | false | false | just (_ , _ , _ , after) = text-at f (trim-start after)
      ... | false | false | nothing =
        not (interrupts r) ∧ not (is-some (fence opts references r)) ∧
        (html-start opts references r ==ℕ 0)

    lazy : List (Line P) → Line P → Bool
    lazy [] l = false
    lazy (m ∷ _) l =
      (indentation (content m) <ᵇ 4) ∧ paragraph-text (unindent 3 (content m)) ∧
      not (is-blank-line (content l)) ∧ not (interrupts (unindent 3 (content l)))

    feed : ℕ → Open → Line P → List (Line P) → List (Block P)
    feed f idle l ls = start f l ls
    feed f st@(in-paragraph x acc) l ls = paragraph-line (shallow l)
      where
      setext : List L → Maybe ℕ
      setext r =
        if all (λ y → is '=' y) (trim r) ∧ head-is '=' r then just 1
        else if all (λ y → is '-' y) (trim r) ∧ head-is '-' r then just 2
        else nothing
      as-heading : ℕ → List (Block P)
      -- A setext heading of the text after any definitions. Without such
      -- text the underline starts a paragraph.
      as-heading depth = from (definitions (joined (reverse acc)))
        where
        in-paragraph′ : List (Line P) → Open
        in-paragraph′ ms = in-paragraph (first-of l) ms
          where
          first-of : Line P → L
          first-of (line (z ∷ _) _) = z
          first-of (line [] _) = x
        from : List (Block P) × List L → List (Block P)
        from (defs , text@(y ∷ ys)) with is-blank-line text
        ... | false =
          defs ++
          heading (span (Located.at y) (Located.at (last-char x (l ∷ []))))
            depth (inlines text) ∷ go f idle ls
        ... | true = defs ++ go f (in-paragraph′ (l ∷ [])) ls
        from (defs , []) = defs ++ go f (in-paragraph′ (l ∷ [])) ls
      header-row : List (Line P) → Maybe (List L)
      header-row (h ∷ []) =
        if gfm ∧ any (is '|') (content h) then just (content h) else nothing
      header-row _ = nothing
      as-table : Maybe (List L) → Maybe (List Align) → List (Block P)
      as-table (just h) (just aligns) with length (cells h) ==ℕ length aligns
      ... | true = go f (in-table x aligns (cells h ∷ []) (last-char x (l ∷ []))) ls
      ... | false = go f (in-paragraph x (l ∷ acc)) ls
      as-table _ _ = go f (in-paragraph x (with-content l (trim-start (content l)) ∷ acc)) ls
      continue : List L → List (Block P)
      continue r with interrupts r
      ... | true = restart f st l ls
      ... | false = as-table (header-row acc) (delimiter-row r)
      underline : List L → Maybe ℕ → List (Block P)
      underline r (just depth) = as-heading depth
      underline r nothing = continue r
      paragraph-line : Maybe (List L) → List (Block P)
      paragraph-line nothing = go f (in-paragraph x (l ∷ acc)) ls
      paragraph-line (just r) with is-blank-line r
      ... | true = close f st ++ go f idle ls
      ... | false = underline r (setext r)
    feed f st@(in-fence x c k ind lang acc) l ls = fence-line (shallow l)
      where
      fence-line : Maybe (List L) → List (Block P)
      fence-line (just r) with closes-fence opts references c k r
      ... | true =
        code (span (Located.at x) (Located.at (last-char x (l ∷ []))))
          lang (literal (reverse acc)) ∷ go f idle ls
      ... | false =
        go f (in-fence x c k ind lang
          (with-content l (unindent ind (content l)) ∷ acc)) ls
      fence-line nothing =
        go f (in-fence x c k ind lang
          (with-content l (unindent ind (content l)) ∷ acc)) ls
    feed f st@(in-indented x acc) l ls
      with is-blank-line (content l) ∨ (4 ≤ᵇ indentation (content l))
    ... | true = go f (in-indented x (with-content l (unindent 4 (content l)) ∷ acc)) ls
    ... | false = restart f st l ls
    feed f st@(in-quote x acc) l ls = quote-line (shallow l)
      where
      quote-line : Maybe (List L) → List (Block P)
      lazy-line : Bool → List (Block P)
      lazy-line true = go f (in-quote x (l ∷ acc)) ls
      lazy-line false = restart f st l ls
      quote-line (just (y ∷ ys)) with is '>' y
      ... | true = go f (in-quote x (with-content l (strip-quote ys) ∷ acc)) ls
      ... | false = lazy-line (lazy acc l)
      quote-line _ = lazy-line (lazy acc l)
    feed f st@(in-list kind w done current) l ls =
      choose-line (is-blank-line (content l)) (w ≤ᵇ indentation (content l))
      where
      add-line : Line P → Entry
      add-line m = entry (Entry.mark current) (Entry.task current) (m ∷ Entry.lines current)
      next-item : Maybe (List L) → List (Block P)
      lazy-line : Bool → List (Block P)
      choose-line : Bool → Bool → List (Block P)
      choose-line true _ =
        go f (in-list kind (if empty-start (Entry.lines current) then 1000 else w) done
               (add-line (with-content l []))) ls
        where
        -- An item that starts with a blank line ends at the next one.
        empty-start : List (Line P) → Bool
        empty-start (m ∷ []) = is-blank-line (content m)
        empty-start _ = false
      choose-line false true =
        go f (in-list kind w done (add-line (with-content l (unindent w (content l))))) ls
      choose-line false false = next-item (shallow l)
      next-item (just r) = choose (marker opts references r)
        where
        choose : Maybe (List-kind × L × ℕ × List L) → List (Block P)
        choose (just (kind′ , y , width , after)) =
          continue (same-kind {P} opts references kind kind′ ∧ not (thematic opts references r))
          where
          begin : ℕ × Entry → List (Block P)
          begin (w′ , e) = go f (in-list kind w′ (current ∷ done) e) ls
          continue : Bool → List (Block P)
          continue true = begin (start-item (indentation (content l)) y width after l)
          continue false = restart f st l ls
        choose nothing = lazy-line (lazy (Entry.lines current) l)
      next-item nothing = lazy-line (lazy (Entry.lines current) l)
      lazy-line true = go f (in-list kind w done (add-line l)) ls
      lazy-line false = restart f st l ls
    feed f st@(in-table x aligns rows last) l ls
      with is-blank-line (content l) | interrupts (unindent 3 (content l))
    ... | true | _ = close f st ++ go f idle ls
    ... | false | true = restart f st l ls
    ... | false | false =
      go f (in-table x aligns (fit (length aligns) (cells (content l)) ∷ rows)
        (last-char last (l ∷ []))) ls
    feed f st@(in-footnote x label acc) l ls
      with is-blank-line (content l) ∨ (4 ≤ᵇ indentation (content l))
    ... | true = go f (in-footnote x label (with-content l (unindent 4 (content l)) ∷ acc)) ls
    ... | false = restart f st l ls

    feed f st@(in-html x k acc) l ls
      with (5 <ᵇ k) ∧ is-blank-line (content l) | html-end opts references k (content l)
    ... | true | _ = close f st ++ go f idle ls
    ... | false | true = close f (in-html x k (l ∷ acc)) ++ go f idle ls
    ... | false | false = go f (in-html x k (l ∷ acc)) ls

    go f st [] = close f st
    go f st (l ∷ ls) = feed f st l ls

    start f l ls = classify (shallow l)
      where
      quoted : L → List L → List (Block P)
      quoted y ys = go f (in-quote y (with-content l (strip-quote ys) ∷ [])) ls
      as-list : Maybe (List-kind × L × ℕ × List L) → List L → List (Block P)
      as-list (just (kind , y , width , after)) r =
        begin (start-item (indentation (content l)) y width after l)
        where
        begin : ℕ × Entry → List (Block P)
        begin (w , e) = go f (in-list kind w [] e) ls
      as-list nothing r = as-footnote (if gfm then footnote-label opts references r else nothing) r
        where
        as-footnote : Maybe (List Char × List L) → List L → List (Block P)
        as-footnote (just (label , rest)) (y ∷ _) =
          go f (in-footnote y label (with-content l (trim-start rest) ∷ [])) ls
        as-footnote _ (y ∷ ys) =
          go f (in-paragraph y (with-content l (y ∷ ys) ∷ [])) ls
        as-footnote _ [] = go f idle ls
      as-fence : Maybe (Char × ℕ × List Char) → List L → List (Block P)
      as-fence (just (c , k , lang)) (y ∷ _) =
        go f (in-fence y c k (indentation (content l)) lang []) ls
      as-fence _ r = choose (thematic opts references r)
        where
        thematic-line : List L → List (Block P)
        thematic-line [] = go f idle ls
        thematic-line (y ∷ ys) = thematic-break (span-of y (trim-end ys)) ∷ go f idle ls
        choose : Bool → List (Block P)
        choose true = thematic-line r
        choose false = as-list (marker opts references r) r
      as-heading : Maybe (ℕ × L × List L) → List L → List (Block P)
      as-heading (just (depth , y , text)) r =
        heading (span (Located.at y) (Located.at (last-char y (l ∷ []))))
          depth (inlines text) ∷ go f idle ls
      as-heading nothing r = as-fence (fence opts references r) r
      classify : Maybe (List L) → List (Block P)
      classify nothing = indented (unindent 4 (content l))
        where
        indented : List L → List (Block P)
        indented [] = go f idle ls
        indented (y ∷ ys) = go f (in-indented y (with-content l (y ∷ ys) ∷ [])) ls
      classify (just []) = go f idle ls
      classify (just (y ∷ ys)) = choose (is-blank-line (y ∷ ys)) (is '>' y)
        where
        choose : Bool → Bool → List (Block P)
        choose true _ = go f idle ls
        choose false true = quoted y ys
        choose false false = as-html (html-start opts references (y ∷ ys))
          where
          as-html : ℕ → List (Block P)
          as-html zero = as-heading (atx opts references (y ∷ ys)) (y ∷ ys)
          as-html k@(suc _) with (k <ᵇ 6) ∧ html-end opts references k (y ∷ ys)
          ... | true = close f (in-html y k (l ∷ [])) ++ go f idle ls
          ... | false = go f (in-html y k (l ∷ [])) ls

    close f idle = []
    close f (in-html x k acc) =
      html-block (span (Located.at x) (Located.at (last-char x acc))) (literal (reverse acc)) ∷ []
    close f (in-paragraph x acc) = paragraph-blocks x (reverse acc)
    close f (in-fence x c k ind lang acc) =
      code (span (Located.at x) (Located.at (last-char x acc))) lang
        (literal (reverse acc)) ∷ []
    close f (in-indented x acc) =
      code (span (Located.at x) (Located.at (last-char x acc))) []
        (literal (reverse (drop-blank-lines acc))) ∷ []
    close zero (in-quote x acc) =
      blockquote (span (Located.at x) (Located.at (last-char x acc))) [] ∷ []
    close (suc f) (in-quote x acc) =
      blockquote (span (Located.at x) (Located.at (last-char x acc)))
        (blocks f (reverse acc)) ∷ []
    close f (in-table x aligns rows last) =
      table (span (Located.at x) (Located.at last)) aligns
        (map (map inlines) (reverse rows)) ∷ []
    close zero (in-footnote x label acc) =
      footnote-definition (span (Located.at x) (Located.at (last-char x acc))) label [] ∷ []
    close (suc f) (in-footnote x label acc) =
      footnote-definition (span (Located.at x) (Located.at (last-char x acc))) label
        (blocks f (reverse acc)) ∷ []
    close zero (in-list kind w done current) = []
    close (suc f) (in-list kind w done current) =
      list (span (Located.at (Entry.mark first)) (Located.at (last-char (Entry.mark current) (Entry.lines current))))
        kind loose (map to-item entries) ∷ []
      where
      entries : List Entry
      entries = reverse (current ∷ done)
      first : Entry
      first = last-entry current done
        where
        last-entry : Entry → List Entry → Entry
        last-entry e [] = e
        last-entry e (d ∷ ds) = last-entry d ds
      -- Items separated by a blank line, or holding one between blocks.
      -- A blank line after the item's first line.
      ends-blank : List (Line P) → Bool
      ends-blank [] = false
      ends-blank (m ∷ []) = false
      ends-blank (m ∷ _ ∷ _) = is-blank-line (content m)
      loose : Bool
      loose =
        any (λ e → ends-blank (Entry.lines e)) done ∨
        any (λ e → spread (reverse (Entry.lines e))) entries
      to-item : Entry → Item P
      to-item (entry mark task ls) =
        item (span (Located.at mark) (Located.at (last-char mark ls))) task
          (blocks f (reverse ls))

  blocks f ls = go f idle ls
