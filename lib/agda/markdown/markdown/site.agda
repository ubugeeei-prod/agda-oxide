{-# OPTIONS --safe --without-K #-}

-- A static site generator as a pure function from an input file map to an
-- output file map.
--
-- Every `.md` file becomes a page: its front matter gives the title and
-- the navigation order, its body is parsed and rendered, and the theme's
-- layout wraps it with the navigation. Other files are copied. The build
-- adds the theme's stylesheet and a JSON search index.
--
-- Links to other pages are rewritten to the relative path of the generated
-- page. A link whose target the build does not generate loses its link and
-- keeps its text, and the build reports it. `links-resolve` proves that
-- every remaining link is external, a fragment, or the relative path of a
-- generated file; `navigation-resolves` proves the same of the navigation.
module markdown.site where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (refl)
open import prelude.equality using (subst)
open import prelude.bool using (Bool; true; false; _∨_; if_then_else_)
open import prelude.char using
  ( _==ᶜ_; is-alphanumeric; is-digit; primCharToNat; primNatToChar; to-lower
  )
open import prelude.list using
  ( List; []; _∷_; _++_; map; concat-map; reverse; All; here; there; _∈_; ∈-++ˡ
  ; All-weaken; ++-identityʳ
  )
open import prelude.logic using (_×_; _,_; Σ)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; _+_; _*_; _∸_; _<ᵇ_)
open import Agda.Builtin.Nat using (div-helper; mod-helper)
open import prelude.ordering using
  ( Ordering; equal; compare-ℕ; compare-char; compare-list; sort-by
  )
open import markdown.front_matter using (Field; read; lookup)
open import markdown.position using (Point)
open import markdown.tree using
  ( Inline; text; emphasis; strong; delete; inline-code; hard-break; link; image
  ; footnote-reference; html; Block; paragraph; heading; thematic-break; blockquote; list
  ; code; table; footnote-definition; html-block; definition; Item; item; Document
  ; document
  )
open import markdown.parse using (parse-chars)
open import markdown.html using
  ( Node; element; void; newline; _≔_; text-of; url; serialize-page; link-element; ul; li
  ; a; href; rel; charset; lang; id; Tag; Safe; h1; h2; h3; h4; h5; h6
  )
  renaming (text to text-node; html to html-tag; head to head-tag; body to body-tag;
            title to title-tag; meta to meta-tag; nav to nav-tag; main to main-tag;
            header to header-tag)
open import markdown.render using (document-nodes-with)
open import markdown.options using (Raw-html)
open import markdown.escape using (unescape)
open import markdown.file_map using (encode)
open import markdown.site_links public using
  ( Path; File-map; segments; join; normalize; directory; is-markdown; output-path
  ; directory-url; relative; is-external; is-fragment; split-fragment; find; leaves; Good
  ; external; fragment; outside; internal; resolve; keep-link; rewrite-inline
  ; rewrite-inlines; rewrite-cells; rewrite-rows; rewrite-block; rewrite-blocks
  ; rewrite-items; inline-links; inlines-links; cells-links; rows-links; block-links
  ; blocks-links; items-links; inline-good; inlines-good; cells-good; rows-good
  ; block-good; blocks-good; items-good
  )

------------------------------------------------------------------------
-- Pages

record Page : Set where
  constructor page
  field
    source : Path
    title : List Char
    -- The front matter's `description`, empty without one.
    description : List Char
    order : ℕ
    blocks : List (Block Point)

output : Page → Path
output p = output-path (Page.source p)

private
  read-number : List Char → Maybe ℕ
  read-number [] = nothing
  read-number (c ∷ cs) = go (c ∷ cs) 0
    where
    go : List Char → ℕ → Maybe ℕ
    digit : Char → List Char → ℕ → Bool → Maybe ℕ
    go [] n = just n
    go (d ∷ ds) n = digit d ds n (is-digit d)
    digit d ds n true = go ds (n * 10 + (primCharToNat d ∸ 48))
    digit d ds n false = nothing

  plain-inline : ∀ {P} → Inline P → List Char
  plain-inlines : ∀ {P} → List (Inline P) → List Char
  plain-inline (text _ cs) = cs
  plain-inline (inline-code _ cs) = cs
  plain-inline (emphasis _ xs) = plain-inlines xs
  plain-inline (strong _ xs) = plain-inlines xs
  plain-inline (delete _ xs) = plain-inlines xs
  plain-inline (link _ _ _ xs) = plain-inlines xs
  plain-inline (image _ _ _ alt) = alt
  plain-inline (html _ cs) = cs
  plain-inline (hard-break _) = ' ' ∷ []
  plain-inline (footnote-reference _ _) = []
  plain-inlines [] = []
  plain-inlines (x ∷ xs) = plain-inline x ++ plain-inlines xs

  first-heading : List (Block Point) → Maybe (List Char)
  first-heading [] = nothing
  first-heading (heading _ _ xs ∷ _) = just (plain-inlines xs)
  first-heading (_ ∷ bs) = first-heading bs

  or-else : ∀ {A : Set} → Maybe A → A → A
  or-else (just x) _ = x
  or-else nothing d = d

-- The text of a page's blocks, for the search index.
plain-block : Block Point → List Char
plain-blocks : List (Block Point) → List Char
plain-items : List (Item Point) → List Char
plain-block (paragraph _ xs) = plain-inlines xs
plain-block (heading _ _ xs) = plain-inlines xs
plain-block (blockquote _ bs) = plain-blocks bs
plain-block (list _ _ _ is) = plain-items is
plain-block (code _ _ v) = v
plain-block (table _ _ rs) = concat-map (concat-map (λ c → plain-inlines c ++ ' ' ∷ [])) rs
plain-block (footnote-definition _ _ bs) = plain-blocks bs
plain-block (thematic-break _) = []
plain-block (html-block _ cs) = cs
plain-block (definition _ _ _ _) = []
plain-blocks [] = []
plain-blocks (b ∷ bs) = plain-block b ++ ' ' ∷ plain-blocks bs
plain-items [] = []
plain-items (item _ _ bs ∷ is) = plain-blocks bs ++ plain-items is

-- A Markdown source file as a page: front matter `title` and `order`, the
-- first heading as the default title, then the path.
read-page : Path → List Char → Page
read-page path contents = from (read contents)
  where
  from : List Field × List Char → Page
  from (fields , body) =
    page path
      (or-else (lookup ('t' ∷ 'i' ∷ 't' ∷ 'l' ∷ 'e' ∷ []) fields)
        (or-else (first-heading parsed) path))
      (or-else (lookup ('d' ∷ 'e' ∷ 's' ∷ 'c' ∷ 'r' ∷ 'i' ∷ 'p' ∷ 't' ∷ 'i' ∷ 'o' ∷ 'n' ∷ []) fields) [])
      (or-else (lookup ('o' ∷ 'r' ∷ 'd' ∷ 'e' ∷ 'r' ∷ []) fields >>=′ read-number) 1000)
      parsed
    where
    parsed : List (Block Point)
    parsed = children (parse-chars body)
      where
      children : Document Point → List (Block Point)
      children (document bs) = bs
    _>>=′_ : Maybe (List Char) → (List Char → Maybe ℕ) → Maybe ℕ
    just x >>=′ f = f x
    nothing >>=′ f = nothing

-- Navigation order: by `order`, then by source path.
compare-pages : Page → Page → Ordering
compare-pages p q = then (compare-ℕ (Page.order p) (Page.order q))
  where
  then : Ordering → Ordering
  then equal = compare-list compare-char (Page.source p) (Page.source q)
  then other = other

------------------------------------------------------------------------
-- Heading anchors

-- The anchor of a heading as GitHub derives it: lower case, spaces as
-- hyphens, other punctuation removed.
slug : List Char → List Char
slug [] = []
slug (c ∷ cs) with is-alphanumeric c | c ==ᶜ ' ' | (c ==ᶜ '-') ∨ (c ==ᶜ '_')
... | true | _ | _ = to-lower c ∷ slug cs
... | false | true | _ = '-' ∷ slug cs
... | false | false | true = c ∷ slug cs
... | false | false | false = slug cs

-- A heading text that ends in `{#anchor}` names its anchor: the text
-- before it and the anchor.
explicit : List Char → Maybe (List Char × List Char)
explicit cs = closing (reverse cs)
  where
  trim : List Char → List Char
  trim [] = []
  trim (c ∷ cs) with c ==ᶜ ' '
  ... | true = trim cs
  ... | false = c ∷ cs
  anchor : List Char → List Char → Maybe (List Char × List Char)
  anchor acc [] = nothing
  anchor acc ('#' ∷ '{' ∷ rest) = choose acc
    where
    choose : List Char → Maybe (List Char × List Char)
    choose [] = nothing
    choose name@(_ ∷ _) = just (reverse (trim rest) , name)
  anchor acc (c ∷ rest) = anchor (c ∷ acc) rest
  closing : List Char → Maybe (List Char × List Char)
  closing ('}' ∷ rest) = anchor [] rest
  closing _ = nothing

-- The text and anchor of a heading.
anchored : List Char → List Char × List Char
anchored cs = from (explicit cs)
  where
  from : Maybe (List Char × List Char) → List Char × List Char
  from (just r) = r
  from nothing = cs , slug cs

-- The second-level headings of blocks: their text and anchor.
outline-of : List (Block Point) → List (List Char × List Char)
outline-of [] = []
outline-of (heading _ 2 xs ∷ bs) = anchored (plain-inlines xs) ∷ outline-of bs
outline-of (_ ∷ bs) = outline-of bs

private
  -- Heading elements get the anchor of their text as `id`.
  with-ids : List Node → List Node
  with-id : Node → Node
  heading-tag? : Tag → Bool
  heading-tag? h1 = true
  heading-tag? h2 = true
  heading-tag? h3 = true
  heading-tag? h4 = true
  heading-tag? h5 = true
  heading-tag? h6 = true
  heading-tag? _ = false
  node-text : List Node → List Char
  node-text [] = []
  node-text (text-node s ∷ ns) = unescape (Safe.chars s) ++ node-text ns
  node-text (element _ _ cs ∷ ns) = node-text cs ++ node-text ns
  node-text (_ ∷ ns) = node-text ns
  with-ids [] = []
  with-ids (n ∷ ns) = with-id n ∷ with-ids ns
  with-id (element t as cs) with heading-tag? t
  ... | true = from (explicit (node-text cs))
    where
    from : Maybe (List Char × List Char) → Node
    from (just (label , anchor)) =
      element t ((id ≔ text-of anchor) ∷ as) (text-node (text-of label) ∷ [])
    from nothing = element t ((id ≔ text-of (slug (node-text cs))) ∷ as) cs
  ... | false = element t as cs
  with-id n = n

------------------------------------------------------------------------
-- Themes

-- What a theme's layout receives for one page.
record Frame : Set where
  constructor frame
  field
    site-name : List Char
    page-title : List Char
    description : List Char
    -- The relative paths from this page to the stylesheet and the index.
    stylesheet : Path
    home : Path
    navigation : List Node
    -- The page's second-level headings: their text and anchor.
    outline : List (List Char × List Char)
    content : List Node

record Theme : Set where
  constructor theme
  field
    stylesheet-path : Path
    stylesheet-text : List Char
    layout : Frame → List Node

default-theme : Theme
default-theme = theme
  ('s' ∷ 't' ∷ 'y' ∷ 'l' ∷ 'e' ∷ '.' ∷ 'c' ∷ 's' ∷ 's' ∷ [])
  ('b' ∷ 'o' ∷ 'd' ∷ 'y' ∷ '{' ∷ 'm' ∷ 'a' ∷ 'x' ∷ '-' ∷ 'w' ∷ 'i' ∷ 'd' ∷ 't' ∷ 'h' ∷ ':' ∷
   '4' ∷ '8' ∷ 'r' ∷ 'e' ∷ 'm' ∷ ';' ∷ 'm' ∷ 'a' ∷ 'r' ∷ 'g' ∷ 'i' ∷ 'n' ∷ ':' ∷ '0' ∷ ' ' ∷
   'a' ∷ 'u' ∷ 't' ∷ 'o' ∷ '}' ∷ '\n' ∷ [])
  layout
  where
  layout : Frame → List Node
  layout (frame site page-title description style home navigation outline content) =
    element html-tag ((lang ≔ text-of ('e' ∷ 'n' ∷ [])) ∷ [])
      (newline ∷
       element head-tag []
         (newline ∷
          void meta-tag ((charset ≔ text-of ('u' ∷ 't' ∷ 'f' ∷ '-' ∷ '8' ∷ [])) ∷ []) ∷ newline ∷
          element title-tag [] (text-node (text-of (page-title ++ ' ' ∷ '·' ∷ ' ' ∷ site)) ∷ []) ∷ newline ∷
          void link-element
            ((rel ≔ text-of ('s' ∷ 't' ∷ 'y' ∷ 'l' ∷ 'e' ∷ 's' ∷ 'h' ∷ 'e' ∷ 'e' ∷ 't' ∷ [])) ∷
             url href style ∷ []) ∷ newline ∷ []) ∷ newline ∷
       element body-tag []
         (newline ∷
          element header-tag [] (element a (url href home ∷ []) (text-node (text-of site) ∷ []) ∷ []) ∷ newline ∷
          navigation ++
          element main-tag [] (newline ∷ content) ∷ newline ∷ []) ∷ newline ∷ []) ∷
    newline ∷ []

------------------------------------------------------------------------
-- Building a site

record Config : Set where
  constructor config
  field
    site-name : List Char
    site-theme : Theme
    -- How raw HTML in the pages is rendered.
    raw-html : Raw-html

-- A link that the build could not resolve: the page and the destination.
record Broken : Set where
  constructor broken
  field
    page-source : Path
    destination : List Char

record Site : Set where
  constructor site
  field
    pages : List Page
    -- Every generated path: the pages, the copied files, the stylesheet
    -- and the search index.
    outputs : List Path
    files : File-map
    diagnostics : List Broken

search-index-path : Path
search-index-path = 's' ∷ 'e' ∷ 'a' ∷ 'r' ∷ 'c' ∷ 'h' ∷ '.' ∷ 'j' ∷ 's' ∷ 'o' ∷ 'n' ∷ []

index-path : Path
index-path = 'i' ∷ 'n' ∷ 'd' ∷ 'e' ∷ 'x' ∷ '.' ∷ 'h' ∷ 't' ∷ 'm' ∷ 'l' ∷ []

-- A JSON string literal.
json-string : List Char → List Char
json-string cs = '"' ∷ concat-map escape cs ++ '"' ∷ []
  where
  hex : ℕ → Char
  hex n = primNatToChar (if n <ᵇ 10 then 48 + n else 87 + n)
  control : Char → List Char
  control c =
    '\\' ∷ 'u' ∷ '0' ∷ '0' ∷
    hex (div-helper 0 15 (primCharToNat c) 15) ∷
    hex (mod-helper 0 15 (primCharToNat c) 15) ∷ []
  escape : Char → List Char
  escape c =
    if c ==ᶜ '"' then '\\' ∷ '"' ∷ []
    else if c ==ᶜ '\\' then '\\' ∷ '\\' ∷ []
    else if c ==ᶜ '\n' then '\\' ∷ 'n' ∷ []
    else if primCharToNat c <ᵇ 32 then control c
    else c ∷ []

private
  json-pair : List Char → List Char → List Char
  json-pair k v = json-string k ++ ':' ∷ v

  page-entry : Page → List Char
  page-entry p =
    '{' ∷ json-pair ('t' ∷ 'i' ∷ 't' ∷ 'l' ∷ 'e' ∷ []) (json-string (Page.title p)) ++
    ',' ∷ json-pair ('u' ∷ 'r' ∷ 'l' ∷ []) (json-string (output p)) ++
    ',' ∷ json-pair ('t' ∷ 'e' ∷ 'x' ∷ 't' ∷ []) (json-string (plain-blocks (Page.blocks p))) ++
    '}' ∷ []

  entries : List Page → List Char
  entries [] = []
  entries (p ∷ []) = page-entry p
  entries (p ∷ ps@(_ ∷ _)) = page-entry p ++ ',' ∷ '\n' ∷ entries ps

-- One entry per page: its title, its path and its text.
search-index : List Page → List Char
search-index ps = '[' ∷ entries ps ++ ']' ∷ '\n' ∷ []

-- The navigation of the page generated at `from`: a link to every page.
navigation : List Page → Path → List Node
navigation ps from =
  element nav-tag [] (newline ∷ element ul [] (newline ∷ concat-map entry ps) ∷ newline ∷ []) ∷
  newline ∷ []
  where
  entry : Page → List Node
  entry p =
    element li [] (element a (url href (relative from (output p)) ∷ [])
      (text-node (text-of (Page.title p)) ∷ []) ∷ []) ∷ newline ∷ []

-- The destinations of the navigation of the page generated at `from`.
navigation-targets : List Page → Path → List (List Char)
navigation-targets ps from = map (λ p → relative from (output p)) ps

-- The rewritten blocks of a page, given every generated path.
page-blocks : List Path → Page → List (Block Point)
page-blocks outs p = rewrite-blocks outs (Page.source p) (output p) (Page.blocks p)

private
  broken-links : List Path → Page → List Broken
  broken-links outs p = go (blocks-links (Page.blocks p))
    where
    go : List (List Char) → List Broken
    keep : List Char → List (List Char) → Maybe (Σ (List Char) (Good outs (output p))) → List Broken
    go [] = []
    go (u ∷ us) = keep u us (resolve outs (Page.source p) (output p) u)
    keep u us (just _) = go us
    keep u us nothing = broken (Page.source p) u ∷ go us

  render-page : Config → List Page → List Path → Page → Path × List Char
  render-page (config name th raw) ps outs p =
    output p ,
    serialize-page
      (Theme.layout th
        (frame name (Page.title p) (Page.description p)
          (relative (output p) (Theme.stylesheet-path th))
          (relative (output p) index-path)
          (navigation ps (output p))
          (outline-of (Page.blocks p))
          (with-ids (document-nodes-with raw (document (page-blocks outs p))))))

  markdown-files : File-map → File-map
  markdown-files [] = []
  markdown-files ((path , contents) ∷ fs) = pick (is-markdown path)
    where
    pick : Bool → File-map
    pick true = (path , contents) ∷ markdown-files fs
    pick false = markdown-files fs

  other-files : File-map → File-map
  other-files [] = []
  other-files ((path , contents) ∷ fs) = pick (is-markdown path)
    where
    pick : Bool → File-map
    pick true = other-files fs
    pick false = (path , contents) ∷ other-files fs

  paths : File-map → List Path
  paths = map (λ { (path , _) → path })

-- Build a site from its source files.
build : Config → File-map → Site
build cfg@(config name th raw) inputs =
  site pages outs
    (map (render-page cfg pages outs) pages ++
     other-files inputs ++
     (Theme.stylesheet-path th , Theme.stylesheet-text th) ∷
     (search-index-path , search-index pages) ∷ [])
    (concat-map (broken-links outs) pages)
  where
  pages : List Page
  pages = sort-by compare-pages
    (map (λ { (path , contents) → read-page path contents }) (markdown-files inputs))
  outs : List Path
  outs =
    map output pages ++ paths (other-files inputs) ++
    Theme.stylesheet-path th ∷ search-index-path ∷ []

------------------------------------------------------------------------
-- Every link of a built site resolves

private
  outputs-of : ∀ ps → All (λ p → output p ∈ map output ps) ps
  outputs-of [] = []
  outputs-of (p ∷ ps) = here refl ∷ All-weaken there (outputs-of ps)

  in-outputs : ∀ cfg inputs → All (λ p → output p ∈ Site.outputs (build cfg inputs))
    (Site.pages (build cfg inputs))
  in-outputs cfg inputs = All-weaken ∈-++ˡ (outputs-of (Site.pages (build cfg inputs)))

-- In every page, each link destination is external, a fragment, or the
-- relative path of a generated file.
links-resolve : ∀ cfg inputs → let s = build cfg inputs in
  All (λ p → All (Good (Site.outputs s) (output p))
                 (blocks-links (page-blocks (Site.outputs s) p)))
    (Site.pages s)
links-resolve cfg inputs = every (Site.pages (build cfg inputs))
  where
  every : ∀ ps → All (λ p → All (Good (Site.outputs (build cfg inputs)) (output p))
    (blocks-links (page-blocks (Site.outputs (build cfg inputs)) p))) ps
  every [] = []
  every (p ∷ ps) =
    blocks-good (Site.outputs (build cfg inputs)) (Page.source p) (output p) (Page.blocks p) ∷
    every ps

-- Every navigation link leads to a generated page.
navigation-resolves : ∀ cfg inputs from → let s = build cfg inputs in
  All (Good (Site.outputs s) from) (navigation-targets (Site.pages s) from)
navigation-resolves cfg inputs from = go (Site.pages (build cfg inputs)) (in-outputs cfg inputs)
  where
  go : ∀ ps → All (λ p → output p ∈ Site.outputs (build cfg inputs)) ps →
    All (Good (Site.outputs (build cfg inputs)) from) (navigation-targets ps from)
  go [] [] = []
  go (p ∷ ps) (i ∷ is) =
    subst (Good _ from) (++-identityʳ (relative from (output p))) (internal [] i) ∷ go ps is

-- The built files in the stream format of `markdown.file_map`, for an
-- evaluator to hand to the build task.
stream : Config → File-map → List Char
stream cfg inputs = encode (Site.files (build cfg inputs))
