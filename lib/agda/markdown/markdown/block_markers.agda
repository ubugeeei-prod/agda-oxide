{-# OPTIONS --safe --without-K #-}

-- Recognize Markdown block openers and the corresponding fence and HTML endings.
module markdown.block_markers where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import prelude.char using (_==ᶜ_; is-digit; primCharToNat)
open import prelude.list using
  ( List; []; _∷_; reverse; length; map; all; any; filter; foldl
  )
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; suc; _+_; _∸_; _*_; _≤ᵇ_)
open import markdown.position using (Located; chars)
open import markdown.tree using (List-kind; bullet; ordered)
open import markdown.lines using
  ( is; blank; span-while; drop-while; trim; is-blank-line; starts-with; head-is; count
  ; drop
  )
open import markdown.inline using (html-after)
open import markdown.options using (Options; Reference)
open import markdown.text using (unescape)

module _ {P : Set} (opts : Options) (references : List Reference) where

  private
    L : Set
    L = Located P

  ----------------------------------------------------------------------
  -- Recognizing the start of a block

  private
    ends-word : List L → Bool
    ends-word [] = true
    ends-word (x ∷ _) = blank x

    -- Remove a closing sequence of `#` that follows a blank.
    unclose : List L → List L
    unclose xs = choose (drop-while (is '#') (reverse xs))
      where
      choose : List L → List L
      choose [] = []
      choose (y ∷ ys) =
        if blank y then reverse (drop-while blank (y ∷ ys)) else xs

  -- An ATX heading: its depth, its first `#` and its content.
  atx : List L → Maybe (ℕ × L × List L)
  atx [] = nothing
  atx (x ∷ xs) =
    if is '#' x ∧ (k ≤ᵇ 6) ∧ ends-word (drop (k ∸ 1) xs)
    then just (k , x , unclose (trim (drop (k ∸ 1) xs)))
    else nothing
    where
    k : ℕ
    k = suc (count '#' xs)

  -- A thematic break: three or more `*`, `-` or `_`, with blanks between.
  thematic : List L → Bool
  thematic [] = false
  thematic (x ∷ xs) =
    (is '*' x ∨ is '-' x ∨ is '_' x) ∧
    all (λ y → is (Located.char x) y ∨ blank y) xs ∧
    (2 ≤ᵇ length (filter (is (Located.char x)) xs))

  -- An opening code fence: the fence character, its length and the
  -- language, the first word of the info string.
  fence : List L → Maybe (Char × ℕ × List Char)
  fence [] = nothing
  fence (x ∷ xs) =
    if (is '`' x ∨ is '~' x) ∧ (3 ≤ᵇ k) ∧ info-ok
    then just (Located.char x , k , unescape (chars (first-word (trim (drop (k ∸ 1) xs)))))
    else nothing
    where
    k : ℕ
    k = suc (count (Located.char x) xs)
    info-ok : Bool
    info-ok = not (is '`' x) ∨ not (any (is '`') (drop (k ∸ 1) xs))
    first-word : List L → List L
    first-word ys = fst (span-while (λ y → not (blank y)) ys)
      where
      fst : List L × List L → List L
      fst (a , _) = a

  closes-fence : Char → ℕ → List L → Bool
  closes-fence c k xs =
    head-is c xs ∧ (k ≤ᵇ count c xs) ∧ is-blank-line (drop (count c xs) xs)

  -- A list marker: the kind, its first character, its width and the
  -- characters after it.
  marker : List L → Maybe (List-kind × L × ℕ × List L)
  marker [] = nothing
  marker (x ∷ xs) =
    if (is '-' x ∨ is '*' x ∨ is '+' x) ∧ ends-word xs
    then just (bullet (Located.char x) , x , 1 , xs)
    else ordinal (span-while (λ y → is-digit (Located.char y)) (x ∷ xs))
    where
    value : List L → ℕ
    value = foldl
      (λ n y → n * 10 + (primCharToNat (Located.char y) ∸ 48)) 0
    ordinal : List L × List L → Maybe (List-kind × L × ℕ × List L)
    ordinal ([] , _) = nothing
    ordinal (_ ∷ _ , []) = nothing
    ordinal (digits@(_ ∷ _) , d ∷ rest) =
      if (length digits ≤ᵇ 9) ∧ (is '.' d ∨ is ')' d) ∧ ends-word rest
      then just (ordered (value digits) (Located.char d) , x ,
                 suc (length digits) , rest)
      else nothing

  same-kind : List-kind → List-kind → Bool
  same-kind (bullet c) (bullet d) = c ==ᶜ d
  same-kind (ordered _ c) (ordered _ d) = c ==ᶜ d
  same-kind _ _ = false

  -- `[^label]:` at the start of a footnote definition: the label and the
  -- characters after the colon.
  footnote-label : List L → Maybe (List Char × List L)
  footnote-label (x ∷ y ∷ xs) =
    if is '[' x ∧ is '^' y then label (span-while (λ z → not (is ']' z)) xs)
    else nothing
    where
    label : List L × List L → Maybe (List Char × List L)
    label (name@(_ ∷ _) , close ∷ colon ∷ rest) =
      if is ':' colon ∧ not (any blank name) then just (chars name , rest)
      else nothing
    label _ = nothing
  footnote-label _ = nothing

  ----------------------------------------------------------------------
  -- HTML blocks

  private
    lower : List L → List Char
    lower ys = map (λ y → prelude.char.to-lower (Located.char y)) ys

    same : List Char → List Char → Bool
    same [] [] = true
    same (a ∷ as) (b ∷ bs) = (a ==ᶜ b) ∧ same as bs
    same _ _ = false

    member : List Char → List (List Char) → Bool
    member n = any (same n)

    t : String → List Char
    t = primStringToList

    raw-tags : List (List Char)
    raw-tags = t "pre" ∷ t "script" ∷ t "style" ∷ t "textarea" ∷ []

    block-tags : List (List Char)
    block-tags = map t
      ("address" ∷ "article" ∷ "aside" ∷ "base" ∷ "basefont" ∷ "blockquote" ∷
       "body" ∷ "caption" ∷ "center" ∷ "col" ∷ "colgroup" ∷ "dd" ∷ "details" ∷
       "dialog" ∷ "dir" ∷ "div" ∷ "dl" ∷ "dt" ∷ "fieldset" ∷ "figcaption" ∷
       "figure" ∷ "footer" ∷ "form" ∷ "frame" ∷ "frameset" ∷ "h1" ∷ "h2" ∷ "h3" ∷
       "h4" ∷ "h5" ∷ "h6" ∷ "head" ∷ "header" ∷ "hr" ∷ "html" ∷ "iframe" ∷
       "legend" ∷ "li" ∷ "link" ∷ "main" ∷ "menu" ∷ "menuitem" ∷ "nav" ∷
       "noframes" ∷ "ol" ∷ "optgroup" ∷ "option" ∷ "p" ∷ "param" ∷ "search" ∷
       "section" ∷ "summary" ∷ "table" ∷ "tbody" ∷ "td" ∷ "tfoot" ∷ "th" ∷
       "thead" ∷ "title" ∷ "tr" ∷ "track" ∷ "ul" ∷ [])

    name-end : List L → Bool
    name-end [] = true
    name-end (y ∷ ys) = blank y ∨ is '>' y ∨ (is '/' y ∧ head-is '>' ys)

    -- Text that occurs somewhere in the characters, case insensitively.
    contains : List Char → List L → Bool
    contains needle [] = false
    contains needle (y ∷ ys) = prefix needle (y ∷ ys) ∨ contains needle ys
      where
      prefix : List Char → List L → Bool
      prefix [] _ = true
      prefix (c ∷ cs) [] = false
      prefix (c ∷ cs) (z ∷ zs) = (prelude.char.to-lower (Located.char z) ==ᶜ c) ∧ prefix cs zs

  -- The kind of HTML block that a line starts, 1 to 7 in the order of the
  -- specification, or 0.
  html-start : List L → ℕ
  html-start [] = 0
  html-start (y ∷ ys) with is '<' y
  ... | false = 0
  ... | true = kind ys
    where
    name : List L → List L × List L
    name zs = span-while (λ z → prelude.char.is-alphanumeric (Located.char z)) zs
    complete : List L → Bool
    complete zs = from (html-after zs)
      where
      from : Maybe (List L) → Bool
      from (just rest) = is-blank-line rest
      from nothing = false
    named : List L → Bool → ℕ
    named zs closing = classify (name zs)
      where
      classify : List L × List L → ℕ
      classify (n , rest) =
        if not closing ∧ member (lower n) raw-tags ∧ name-end rest then 1
        else if member (lower n) block-tags ∧ name-end rest then 6
        else if complete ys then 7
        else 0
    kind : List L → ℕ
    kind zs =
      if starts-with (t "!--") zs then 2
      else if starts-with (t "?") zs then 3
      else if starts-with (t "![CDATA[") zs then 5
      else if head-is '!' zs ∧ letter (drop 1 zs) then 4
      else if head-is '/' zs then named (drop 1 zs) true
      else named zs false
      where
      letter : List L → Bool
      letter [] = false
      letter (z ∷ _) = prelude.char.is-alpha (Located.char z)

  -- Whether a line ends an HTML block of kinds 1 to 5.
  html-end : ℕ → List L → Bool
  html-end 1 ys =
    contains (t "</script>") ys ∨ contains (t "</pre>") ys ∨
    contains (t "</style>") ys ∨ contains (t "</textarea>") ys
  html-end 2 ys = contains (t "-->") ys
  html-end 3 ys = contains (t "?>") ys
  html-end 4 ys = contains (t ">") ys
  html-end 5 ys = contains (t "]]>") ys
  html-end _ ys = false
