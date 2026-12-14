{-# OPTIONS --safe --without-K #-}

-- The document tree: an mdast-compatible shape over any position type.
--
-- Node kinds follow mdast and its GFM extensions: paragraphs, headings,
-- thematic breaks, block quotes, lists with task items, code, tables and
-- footnote definitions; text, emphasis, strong, delete, inline code, breaks,
-- links, images and footnote references. Soft line breaks stay inside text
-- as '\n', as in mdast.
module markdown.tree where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool)
open import prelude.equality using (cong; cong₂; trans; sym)
open import prelude.list using (List; []; _∷_; _++_; map; map-++)
open import prelude.maybe using (Maybe)
open import prelude.nat using (ℕ)
open import markdown.position using (Span; span)

data Align : Set where
  align-none align-left align-center align-right : Align

data List-kind : Set where
  bullet : Char → List-kind
  -- The start number and the delimiter, '.' or ')'.
  ordered : ℕ → Char → List-kind

data Inline (P : Set) : Set where
  text : Span P → List Char → Inline P
  emphasis : Span P → List (Inline P) → Inline P
  strong : Span P → List (Inline P) → Inline P
  delete : Span P → List (Inline P) → Inline P
  inline-code : Span P → List Char → Inline P
  hard-break : Span P → Inline P
  -- The destination, the title and the link text.
  link : Span P → List Char → Maybe (List Char) → List (Inline P) → Inline P
  -- The source and the alternative text.
  image : Span P → List Char → Maybe (List Char) → List Char → Inline P
  -- Raw HTML as written. The renderer escapes it.
  html : Span P → List Char → Inline P
  footnote-reference : Span P → List Char → Inline P

data Block (P : Set) : Set
data Item (P : Set) : Set

data Block P where
  paragraph : Span P → List (Inline P) → Block P
  -- The depth, 1 to 6.
  heading : Span P → ℕ → List (Inline P) → Block P
  thematic-break : Span P → Block P
  blockquote : Span P → List (Block P) → Block P
  -- `true` when the list is loose (mdast's `spread`).
  list : Span P → List-kind → Bool → List (Item P) → Block P
  -- The info string's first word and the literal content.
  code : Span P → List Char → List Char → Block P
  -- The column alignments, then the rows of cells; the first row is the
  -- header.
  table : Span P → List Align → List (List (List (Inline P))) → Block P
  footnote-definition : Span P → List Char → List (Block P) → Block P
  -- An HTML block as written. The renderer escapes it.
  html-block : Span P → List Char → Block P
  -- A link reference definition: the label, the destination and the title.
  definition : Span P → List Char → List Char → Maybe (List Char) → Block P

data Item P where
  -- `nothing` for an ordinary item, `just checked` for a task item.
  item : Span P → Maybe Bool → List (Block P) → Item P

data Document (P : Set) : Set where
  document : List (Block P) → Document P

children : ∀ {P} → Document P → List (Block P)
children (document bs) = bs

------------------------------------------------------------------------
-- Changing the position type

map-span : ∀ {P Q} → (P → Q) → Span P → Span Q
map-span f (span a b) = span (f a) (f b)

map-inline : ∀ {P Q} → (P → Q) → Inline P → Inline Q
map-inlines : ∀ {P Q} → (P → Q) → List (Inline P) → List (Inline Q)

map-inline f (text s cs) = text (map-span f s) cs
map-inline f (emphasis s xs) = emphasis (map-span f s) (map-inlines f xs)
map-inline f (strong s xs) = strong (map-span f s) (map-inlines f xs)
map-inline f (delete s xs) = delete (map-span f s) (map-inlines f xs)
map-inline f (inline-code s cs) = inline-code (map-span f s) cs
map-inline f (hard-break s) = hard-break (map-span f s)
map-inline f (link s u t xs) = link (map-span f s) u t (map-inlines f xs)
map-inline f (image s u t a) = image (map-span f s) u t a
map-inline f (html s cs) = html (map-span f s) cs
map-inline f (footnote-reference s l) = footnote-reference (map-span f s) l

map-inlines f [] = []
map-inlines f (x ∷ xs) = map-inline f x ∷ map-inlines f xs

map-cells : ∀ {P Q} → (P → Q) → List (List (Inline P)) → List (List (Inline Q))
map-cells f [] = []
map-cells f (c ∷ cs) = map-inlines f c ∷ map-cells f cs

map-rows : ∀ {P Q} → (P → Q) →
  List (List (List (Inline P))) → List (List (List (Inline Q)))
map-rows f [] = []
map-rows f (r ∷ rs) = map-cells f r ∷ map-rows f rs

map-block : ∀ {P Q} → (P → Q) → Block P → Block Q
map-blocks : ∀ {P Q} → (P → Q) → List (Block P) → List (Block Q)
map-items : ∀ {P Q} → (P → Q) → List (Item P) → List (Item Q)

map-block f (paragraph s xs) = paragraph (map-span f s) (map-inlines f xs)
map-block f (heading s d xs) = heading (map-span f s) d (map-inlines f xs)
map-block f (thematic-break s) = thematic-break (map-span f s)
map-block f (blockquote s bs) = blockquote (map-span f s) (map-blocks f bs)
map-block f (list s k l is) = list (map-span f s) k l (map-items f is)
map-block f (code s i v) = code (map-span f s) i v
map-block f (table s as rs) = table (map-span f s) as (map-rows f rs)
map-block f (footnote-definition s l bs) =
  footnote-definition (map-span f s) l (map-blocks f bs)
map-block f (html-block s cs) = html-block (map-span f s) cs
map-block f (definition s l u t) = definition (map-span f s) l u t

map-blocks f [] = []
map-blocks f (b ∷ bs) = map-block f b ∷ map-blocks f bs

map-items f [] = []
map-items f (item s c bs ∷ is) =
  item (map-span f s) c (map-blocks f bs) ∷ map-items f is

map-document : ∀ {P Q} → (P → Q) → Document P → Document Q
map-document f (document bs) = document (map-blocks f bs)

------------------------------------------------------------------------
-- Every position a tree holds

span-points : ∀ {P} → Span P → List P
span-points (span a b) = a ∷ b ∷ []

inline-points : ∀ {P} → Inline P → List P
inlines-points : ∀ {P} → List (Inline P) → List P

inline-points (text s _) = span-points s
inline-points (emphasis s xs) = span-points s ++ inlines-points xs
inline-points (strong s xs) = span-points s ++ inlines-points xs
inline-points (delete s xs) = span-points s ++ inlines-points xs
inline-points (inline-code s _) = span-points s
inline-points (hard-break s) = span-points s
inline-points (link s _ _ xs) = span-points s ++ inlines-points xs
inline-points (image s _ _ _) = span-points s
inline-points (html s _) = span-points s
inline-points (footnote-reference s _) = span-points s

inlines-points [] = []
inlines-points (x ∷ xs) = inline-points x ++ inlines-points xs

cells-points : ∀ {P} → List (List (Inline P)) → List P
cells-points [] = []
cells-points (c ∷ cs) = inlines-points c ++ cells-points cs

rows-points : ∀ {P} → List (List (List (Inline P))) → List P
rows-points [] = []
rows-points (r ∷ rs) = cells-points r ++ rows-points rs

block-points : ∀ {P} → Block P → List P
blocks-points : ∀ {P} → List (Block P) → List P
items-points : ∀ {P} → List (Item P) → List P

block-points (paragraph s xs) = span-points s ++ inlines-points xs
block-points (heading s _ xs) = span-points s ++ inlines-points xs
block-points (thematic-break s) = span-points s
block-points (blockquote s bs) = span-points s ++ blocks-points bs
block-points (list s _ _ is) = span-points s ++ items-points is
block-points (code s _ _) = span-points s
block-points (table s _ rs) = span-points s ++ rows-points rs
block-points (footnote-definition s _ bs) = span-points s ++ blocks-points bs
block-points (html-block s _) = span-points s
block-points (definition s _ _ _) = span-points s

blocks-points [] = []
blocks-points (b ∷ bs) = block-points b ++ blocks-points bs

items-points [] = []
items-points (item s _ bs ∷ is) =
  (span-points s ++ blocks-points bs) ++ items-points is

document-points : ∀ {P} → Document P → List P
document-points (document bs) = blocks-points bs

------------------------------------------------------------------------
-- Mapping positions maps the points

private
  joined : ∀ {P Q : Set} (f : P → Q) xs ys {xs′ ys′} →
    xs′ ≡ map f xs → ys′ ≡ map f ys → xs′ ++ ys′ ≡ map f (xs ++ ys)
  joined f xs ys p q = trans (cong₂ _++_ p q) (sym (map-++ f xs ys))

span-natural : ∀ {P Q} (f : P → Q) s →
  span-points (map-span f s) ≡ map f (span-points s)
span-natural f (span a b) = refl

inline-natural : ∀ {P Q} (f : P → Q) x →
  inline-points (map-inline f x) ≡ map f (inline-points x)
inlines-natural : ∀ {P Q} (f : P → Q) xs →
  inlines-points (map-inlines f xs) ≡ map f (inlines-points xs)

inline-natural f (text s _) = span-natural f s
inline-natural f (emphasis s xs) =
  joined f (span-points s) (inlines-points xs) (span-natural f s) (inlines-natural f xs)
inline-natural f (strong s xs) =
  joined f (span-points s) (inlines-points xs) (span-natural f s) (inlines-natural f xs)
inline-natural f (delete s xs) =
  joined f (span-points s) (inlines-points xs) (span-natural f s) (inlines-natural f xs)
inline-natural f (inline-code s _) = span-natural f s
inline-natural f (hard-break s) = span-natural f s
inline-natural f (link s _ _ xs) =
  joined f (span-points s) (inlines-points xs) (span-natural f s) (inlines-natural f xs)
inline-natural f (image s _ _ _) = span-natural f s
inline-natural f (html s _) = span-natural f s
inline-natural f (footnote-reference s _) = span-natural f s

inlines-natural f [] = refl
inlines-natural f (x ∷ xs) =
  joined f (inline-points x) (inlines-points xs) (inline-natural f x) (inlines-natural f xs)

cells-natural : ∀ {P Q} (f : P → Q) cs →
  cells-points (map-cells f cs) ≡ map f (cells-points cs)
cells-natural f [] = refl
cells-natural f (c ∷ cs) =
  joined f (inlines-points c) (cells-points cs) (inlines-natural f c) (cells-natural f cs)

rows-natural : ∀ {P Q} (f : P → Q) rs →
  rows-points (map-rows f rs) ≡ map f (rows-points rs)
rows-natural f [] = refl
rows-natural f (r ∷ rs) =
  joined f (cells-points r) (rows-points rs) (cells-natural f r) (rows-natural f rs)

block-natural : ∀ {P Q} (f : P → Q) b →
  block-points (map-block f b) ≡ map f (block-points b)
blocks-natural : ∀ {P Q} (f : P → Q) bs →
  blocks-points (map-blocks f bs) ≡ map f (blocks-points bs)
items-natural : ∀ {P Q} (f : P → Q) is →
  items-points (map-items f is) ≡ map f (items-points is)

block-natural f (paragraph s xs) =
  joined f (span-points s) (inlines-points xs) (span-natural f s) (inlines-natural f xs)
block-natural f (heading s _ xs) =
  joined f (span-points s) (inlines-points xs) (span-natural f s) (inlines-natural f xs)
block-natural f (thematic-break s) = span-natural f s
block-natural f (blockquote s bs) =
  joined f (span-points s) (blocks-points bs) (span-natural f s) (blocks-natural f bs)
block-natural f (list s _ _ is) =
  joined f (span-points s) (items-points is) (span-natural f s) (items-natural f is)
block-natural f (code s _ _) = span-natural f s
block-natural f (table s _ rs) =
  joined f (span-points s) (rows-points rs) (span-natural f s) (rows-natural f rs)
block-natural f (footnote-definition s _ bs) =
  joined f (span-points s) (blocks-points bs) (span-natural f s) (blocks-natural f bs)
block-natural f (html-block s _) = span-natural f s
block-natural f (definition s _ _ _) = span-natural f s

blocks-natural f [] = refl
blocks-natural f (b ∷ bs) =
  joined f (block-points b) (blocks-points bs) (block-natural f b) (blocks-natural f bs)

items-natural f [] = refl
items-natural f (item s _ bs ∷ is) =
  joined f (span-points s ++ blocks-points bs) (items-points is)
    (joined f (span-points s) (blocks-points bs) (span-natural f s) (blocks-natural f bs))
    (items-natural f is)

document-natural : ∀ {P Q} (f : P → Q) d →
  document-points (map-document f d) ≡ map f (document-points d)
document-natural f (document bs) = blocks-natural f bs
