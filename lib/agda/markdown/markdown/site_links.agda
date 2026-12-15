{-# OPTIONS --safe --without-K #-}

-- Classify and rewrite document links relative to the generated paths.
module markdown.site_links where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false; _∧_; _∨_)
open import prelude.char using (_==ᶜ_; is-alpha; is-alphanumeric)
open import prelude.decidable using (yes; no)
open import prelude.list using
  ( List; []; _∷_; _++_; length; reverse; replicate; foldl; All; here; there; _∈_; All-++
  ; All-++⁻
  )
open import prelude.logic using (_×_; _,_; Σ)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc)
open import prelude.string using (_≟ᶜˢ_)
open import markdown.position using (Point; Span)
open import markdown.tree using
  ( Inline; text; emphasis; strong; delete; inline-code; hard-break; link; image
  ; footnote-reference; html; Block; paragraph; heading; thematic-break; blockquote; list
  ; code; table; footnote-definition; html-block; definition; Item; item
  )

Path : Set
Path = List Char

File-map : Set
File-map = List (Path × List Char)

------------------------------------------------------------------------
-- Paths

private
  slash : Char → Bool
  slash c = c ==ᶜ '/'

-- The segments of a path between slashes.
segments : Path → List Path
segments cs = go [] cs
  where
  go : List Char → List Char → List Path
  pick : List Char → Char → List Char → Bool → List Path
  go acc [] = reverse acc ∷ []
  go acc (c ∷ cs) = pick acc c cs (slash c)
  pick acc c cs true = reverse acc ∷ go [] cs
  pick acc c cs false = go (c ∷ acc) cs

join : List Path → Path
join [] = []
join (s ∷ []) = s
join (s ∷ ss@(_ ∷ _)) = s ++ '/' ∷ join ss

private
  dot : Path → Bool
  dot ('.' ∷ []) = true
  dot _ = false

  dots : Path → Bool
  dots ('.' ∷ '.' ∷ []) = true
  dots _ = false

-- Resolve `.` and `..` segments. A `..` above the root is dropped.
normalize : List Path → List Path
normalize ss = reverse (foldl step [] ss)
  where
  pop : List Path → List Path
  pop [] = []
  pop (_ ∷ rest) = rest
  choose : List Path → Path → Bool → Bool → List Path
  choose acc s true _ = acc
  choose acc s false true = pop acc
  choose acc s false false = s ∷ acc
  step : List Path → Path → List Path
  step acc [] = acc
  step acc s@(_ ∷ _) = choose acc s (dot s) (dots s)

directory : Path → List Path
directory p = init (segments p)
  where
  init : List Path → List Path
  init [] = []
  init (_ ∷ []) = []
  init (s ∷ ss@(_ ∷ _)) = s ∷ init ss

private
  md : List Char
  md = '.' ∷ 'm' ∷ 'd' ∷ []

  html-extension : List Char
  html-extension = '.' ∷ 'h' ∷ 't' ∷ 'm' ∷ 'l' ∷ []

  ends-with : List Char → List Char → Bool
  ends-with suffix cs = prefix (reverse suffix) (reverse cs)
    where
    prefix : List Char → List Char → Bool
    prefix [] _ = true
    prefix (_ ∷ _) [] = false
    prefix (x ∷ xs) (y ∷ ys) = (x ==ᶜ y) ∧ prefix xs ys

is-markdown : Path → Bool
is-markdown = ends-with md

-- `guide/intro.md` is generated as `guide/intro.html`.
output-path : Path → Path
output-path p = choose (is-markdown p)
  where
  choose : Bool → Path
  choose true = reverse (drop-md (reverse p)) ++ html-extension
    where
    drop-md : List Char → List Char
    drop-md (_ ∷ _ ∷ _ ∷ rest) = rest
    drop-md rest = rest
  choose false = p

-- A link to `…/index.html` names the directory, as servers resolve it.
directory-url : Path → Path
directory-url p = from (ends-with index p)
  where
  index : List Char
  index = 'i' ∷ 'n' ∷ 'd' ∷ 'e' ∷ 'x' ∷ '.' ∷ 'h' ∷ 't' ∷ 'm' ∷ 'l' ∷ []
  from : Bool → Path
  from true = nonempty (reverse (prelude.list.drop 10 (reverse p)))
    where
    nonempty : Path → Path
    nonempty [] = '.' ∷ '/' ∷ []
    nonempty q@(_ ∷ _) = q
  from false = p

-- The path from the directory of `from` to `to`.
relative : Path → Path → Path
relative from to = directory-url (join (strip (directory from) (segments to)))
  where
  ups : List Path → List Path
  ups ss = replicate (length ss) ('.' ∷ '.' ∷ [])
  strip : List Path → List Path → List Path
  strip (d ∷ ds) (t ∷ ts@(_ ∷ _)) with d ≟ᶜˢ t
  ... | yes _ = strip ds ts
  ... | no _ = ups (d ∷ ds) ++ t ∷ ts
  strip ds ts = ups ds ++ ts

------------------------------------------------------------------------
-- Classifying link destinations

-- A destination with a scheme, such as `https:` or `mailto:`, or one that
-- starts with `//`.
is-external : List Char → Bool
is-external ('/' ∷ '/' ∷ _) = true
is-external (c ∷ cs) = is-alpha c ∧ scheme cs
  where
  scheme : List Char → Bool
  pick : Char → List Char → Bool → Bool
  scheme [] = false
  scheme (d ∷ ds) = pick d ds (d ==ᶜ ':')
  pick d ds true = true
  pick d ds false =
    (is-alphanumeric d ∨ (d ==ᶜ '+') ∨ (d ==ᶜ '-') ∨ (d ==ᶜ '.')) ∧ scheme ds
is-external [] = false

is-fragment : List Char → Bool
is-fragment ('#' ∷ _) = true
is-fragment _ = false

-- The destination without its fragment, and the fragment with its `#`.
split-fragment : List Char → List Char × List Char
split-fragment [] = [] , []
split-fragment (c ∷ cs) = pick (c ==ᶜ '#')
  where
  pick : Bool → List Char × List Char
  pick true = [] , c ∷ cs
  pick false = add (split-fragment cs)
    where
    add : List Char × List Char → List Char × List Char
    add (p , f) = c ∷ p , f

find : (t : Path) (outs : List Path) → Maybe (t ∈ outs)
find t [] = nothing
find t (o ∷ os) with t ≟ᶜˢ o
... | yes same = just (here same)
... | no _ = later (find t os)
  where
  later : Maybe (t ∈ os) → Maybe (t ∈ o ∷ os)
  later (just i) = just (there i)
  later nothing = nothing

-- Whether a relative destination climbs above the root of the site from
-- the directory of `from`, as `../playground/` does from `index.html`.
-- The build cannot check such a target, so it keeps the link as written.
leaves : Path → List Char → Bool
leaves from u = climb (length (directory from)) (segments (first (split-fragment u)))
  where
  first : List Char × List Char → List Char
  first (q , _) = q
  climb : ℕ → List Path → Bool
  climb depth [] = false
  climb depth (('.' ∷ '.' ∷ []) ∷ ss) = up depth ss
    where
    up : ℕ → List Path → Bool
    up zero _ = true
    up (suc d) ss′ = climb d ss′
  climb depth (_ ∷ ss) = climb (suc depth) ss

-- A link destination in a page generated at `from`, given the generated
-- files `outs`.
data Good (outs : List Path) (from : Path) : List Char → Set where
  external : ∀ {u} → is-external u ≡ true → Good outs from u
  fragment : ∀ {u} → is-fragment u ≡ true → Good outs from u
  outside : ∀ {u} → leaves from u ≡ true → Good outs from u
  internal : ∀ {t} f → t ∈ outs → Good outs from (relative from t ++ f)

-- The page-relative destination of a link from the page generated at
-- `from`, whose source is `source`, or nothing when its target is not
-- generated.
resolve : (outs : List Path) (source from : Path) (u : List Char) →
  Maybe (Σ (List Char) (Good outs from))
resolve outs source from u = choose (is-external u) refl (is-fragment u) refl (leaves from u) refl
  where
  target : Path
  target = output-path (join (normalize (directory source ++ segments (fst (split-fragment u)))))
    where
    fst : List Char × List Char → List Char
    fst (p , _) = p
  frag : List Char
  frag = snd (split-fragment u)
    where
    snd : List Char × List Char → List Char
    snd (_ , f) = f
  inside : Maybe (target ∈ outs) → Maybe (Σ (List Char) (Good outs from))
  inside (just i) = just (relative from target ++ frag , internal frag i)
  inside nothing = nothing
  choose : ∀ e → is-external u ≡ e → ∀ g → is-fragment u ≡ g → ∀ l → leaves from u ≡ l →
    Maybe (Σ (List Char) (Good outs from))
  choose true p _ _ _ _ = just (u , external p)
  choose false _ true q _ _ = just (u , fragment q)
  choose false _ false _ true r = just (u , outside r)
  choose false _ false _ false _ = inside (find target outs)

------------------------------------------------------------------------
-- Rewriting the links of a document

module _ (outs : List Path) (source from : Path) where

  -- A resolved link keeps its rewritten destination; an unresolved one
  -- leaves its text.
  keep-link : Span Point → Maybe (List Char) → List (Inline Point) →
    Maybe (Σ (List Char) (Good outs from)) → List (Inline Point)
  keep-link s t xs (just (h , _)) = link s h t xs ∷ []
  keep-link s t xs nothing = xs

  rewrite-inline : Inline Point → List (Inline Point)
  rewrite-inlines : List (Inline Point) → List (Inline Point)

  rewrite-inline (link s u t xs) = keep-link s t (rewrite-inlines xs) (resolve outs source from u)
  rewrite-inline (emphasis s xs) = emphasis s (rewrite-inlines xs) ∷ []
  rewrite-inline (strong s xs) = strong s (rewrite-inlines xs) ∷ []
  rewrite-inline (delete s xs) = delete s (rewrite-inlines xs) ∷ []
  rewrite-inline x@(text _ _) = x ∷ []
  rewrite-inline x@(inline-code _ _) = x ∷ []
  rewrite-inline x@(hard-break _) = x ∷ []
  rewrite-inline x@(image _ _ _ _) = x ∷ []
  rewrite-inline x@(html _ _) = x ∷ []
  rewrite-inline x@(footnote-reference _ _) = x ∷ []

  rewrite-inlines [] = []
  rewrite-inlines (x ∷ xs) = rewrite-inline x ++ rewrite-inlines xs

  rewrite-cells : List (List (Inline Point)) → List (List (Inline Point))
  rewrite-cells [] = []
  rewrite-cells (c ∷ cs) = rewrite-inlines c ∷ rewrite-cells cs

  rewrite-rows : List (List (List (Inline Point))) → List (List (List (Inline Point)))
  rewrite-rows [] = []
  rewrite-rows (r ∷ rs) = rewrite-cells r ∷ rewrite-rows rs

  rewrite-block : Block Point → Block Point
  rewrite-blocks : List (Block Point) → List (Block Point)
  rewrite-items : List (Item Point) → List (Item Point)

  rewrite-block (paragraph s xs) = paragraph s (rewrite-inlines xs)
  rewrite-block (heading s d xs) = heading s d (rewrite-inlines xs)
  rewrite-block (blockquote s bs) = blockquote s (rewrite-blocks bs)
  rewrite-block (list s k l is) = list s k l (rewrite-items is)
  rewrite-block (table s as rs) = table s as (rewrite-rows rs)
  rewrite-block (footnote-definition s l bs) = footnote-definition s l (rewrite-blocks bs)
  rewrite-block b@(thematic-break _) = b
  rewrite-block b@(code _ _ _) = b
  rewrite-block b@(html-block _ _) = b
  rewrite-block b@(definition _ _ _ _) = b

  rewrite-blocks [] = []
  rewrite-blocks (b ∷ bs) = rewrite-block b ∷ rewrite-blocks bs

  rewrite-items [] = []
  rewrite-items (item s t bs ∷ is) = item s t (rewrite-blocks bs) ∷ rewrite-items is

------------------------------------------------------------------------
-- The destinations of a document's links

inline-links : ∀ {P} → Inline P → List (List Char)
inlines-links : ∀ {P} → List (Inline P) → List (List Char)

inline-links (link _ u _ xs) = u ∷ inlines-links xs
inline-links (emphasis _ xs) = inlines-links xs
inline-links (strong _ xs) = inlines-links xs
inline-links (delete _ xs) = inlines-links xs
inline-links (text _ _) = []
inline-links (inline-code _ _) = []
inline-links (hard-break _) = []
inline-links (image _ _ _ _) = []
inline-links (html _ _) = []
inline-links (footnote-reference _ _) = []

inlines-links [] = []
inlines-links (x ∷ xs) = inline-links x ++ inlines-links xs

cells-links : ∀ {P} → List (List (Inline P)) → List (List Char)
cells-links [] = []
cells-links (c ∷ cs) = inlines-links c ++ cells-links cs

rows-links : ∀ {P} → List (List (List (Inline P))) → List (List Char)
rows-links [] = []
rows-links (r ∷ rs) = cells-links r ++ rows-links rs

block-links : ∀ {P} → Block P → List (List Char)
blocks-links : ∀ {P} → List (Block P) → List (List Char)
items-links : ∀ {P} → List (Item P) → List (List Char)

block-links (paragraph _ xs) = inlines-links xs
block-links (heading _ _ xs) = inlines-links xs
block-links (blockquote _ bs) = blocks-links bs
block-links (list _ _ _ is) = items-links is
block-links (table _ _ rs) = rows-links rs
block-links (footnote-definition _ _ bs) = blocks-links bs
block-links (thematic-break _) = []
block-links (code _ _ _) = []
block-links (html-block _ _) = []
block-links (definition _ _ _ _) = []

blocks-links [] = []
blocks-links (b ∷ bs) = block-links b ++ blocks-links bs

items-links [] = []
items-links (item _ _ bs ∷ is) = blocks-links bs ++ items-links is

------------------------------------------------------------------------
-- Every rewritten link resolves

module _ (outs : List Path) (source from : Path) where

  private
    G : List Char → Set
    G = Good outs from

    keep-good : ∀ s t xs r → All G (inlines-links xs) →
      All G (inlines-links (keep-link outs source from s t xs r))
    keep-good s t xs (just (h , g)) p = g ∷ All-++ p []
    keep-good s t xs nothing p = p

  inline-good : ∀ x → All G (inlines-links (rewrite-inline outs source from x))
  inlines-good : ∀ xs → All G (inlines-links (rewrite-inlines outs source from xs))

  inline-good (link s u t xs) =
    keep-good s t (rewrite-inlines outs source from xs) (resolve outs source from u)
      (inlines-good xs)
  inline-good (emphasis s xs) = All-++ (inlines-good xs) []
  inline-good (strong s xs) = All-++ (inlines-good xs) []
  inline-good (delete s xs) = All-++ (inlines-good xs) []
  inline-good (text _ _) = []
  inline-good (inline-code _ _) = []
  inline-good (hard-break _) = []
  inline-good (image _ _ _ _) = []
  inline-good (html _ _) = []
  inline-good (footnote-reference _ _) = []

  inlines-good [] = []
  inlines-good (x ∷ xs) = links-++ (rewrite-inline outs source from x) (inline-good x) (inlines-good xs)
    where
    links-++ : ∀ ys {zs} → All G (inlines-links ys) → All G (inlines-links zs) →
      All G (inlines-links (ys ++ zs))
    links-++ [] p q = q
    links-++ (y ∷ ys) p q = halves (All-++⁻ (inline-links y) p)
      where
      halves : All G (inline-links y) × All G (inlines-links ys) →
        All G (inlines-links ((y ∷ ys) ++ _))
      halves (l , r) = All-++ l (links-++ ys r q)


  cells-good : ∀ cs → All G (cells-links (rewrite-cells outs source from cs))
  cells-good [] = []
  cells-good (c ∷ cs) = All-++ (inlines-good c) (cells-good cs)

  rows-good : ∀ rs → All G (rows-links (rewrite-rows outs source from rs))
  rows-good [] = []
  rows-good (r ∷ rs) = All-++ (cells-good r) (rows-good rs)

  block-good : ∀ b → All G (block-links (rewrite-block outs source from b))
  blocks-good : ∀ bs → All G (blocks-links (rewrite-blocks outs source from bs))
  items-good : ∀ is → All G (items-links (rewrite-items outs source from is))

  block-good (paragraph s xs) = inlines-good xs
  block-good (heading s d xs) = inlines-good xs
  block-good (blockquote s bs) = blocks-good bs
  block-good (list s k l is) = items-good is
  block-good (table s as rs) = rows-good rs
  block-good (footnote-definition s l bs) = blocks-good bs
  block-good (thematic-break _) = []
  block-good (code _ _ _) = []
  block-good (html-block _ _) = []
  block-good (definition _ _ _ _) = []

  blocks-good [] = []
  blocks-good (b ∷ bs) = All-++ (block-good b) (blocks-good bs)

  items-good [] = []
  items-good (item s t bs ∷ is) = All-++ (blocks-good bs) (items-good is)
