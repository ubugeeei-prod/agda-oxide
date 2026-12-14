{-# OPTIONS --safe --without-K #-}

-- A typed HTML tree and its serialization.
--
-- Serialization goes through tokens. A token is either a piece of the
-- fixed markup vocabulary below, whose characters depend only on the tag
-- or attribute it names, or escaped content. Every character that comes
-- from a document therefore reaches the output escaped: text and attribute
-- values hold `Safe` text, which only `escape` produces, and the markup
-- around them is fixed. Link destinations also pass `sanitize`, which
-- removes `javascript:`, `vbscript:` and `data:` URLs.
module markdown.html where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false; _∨_; _∧_; not)
open import prelude.char using (_==ᶜ_; to-lower; is-blank)
open import prelude.list using (List; []; _∷_; _++_; concat-map; map)
open import markdown.escape using (Escaped; escape; escape-escaped; escaped-++)

-- Text that is safe in HTML content and in a double-quoted attribute.
record Safe : Set where
  constructor safe
  field
    chars : List Char
    escaped : Escaped chars

text-of : List Char → Safe
text-of cs = safe (escape cs) (escape-escaped cs)

empty : Safe
empty = safe [] Escaped.[]

------------------------------------------------------------------------
-- The vocabulary

data Tag : Set where
  html head body title meta link-element style nav main header footer
    div span section aside article : Tag
  h1 h2 h3 h4 h5 h6 p blockquote ul ol li pre code em strong del a img hr
    br table thead tbody tr th td sup input : Tag
  sub kbd dl dt dd details summary : Tag

tag-name : Tag → List Char
tag-name html = 'h' ∷ 't' ∷ 'm' ∷ 'l' ∷ []
tag-name head = 'h' ∷ 'e' ∷ 'a' ∷ 'd' ∷ []
tag-name body = 'b' ∷ 'o' ∷ 'd' ∷ 'y' ∷ []
tag-name title = 't' ∷ 'i' ∷ 't' ∷ 'l' ∷ 'e' ∷ []
tag-name meta = 'm' ∷ 'e' ∷ 't' ∷ 'a' ∷ []
tag-name link-element = 'l' ∷ 'i' ∷ 'n' ∷ 'k' ∷ []
tag-name style = 's' ∷ 't' ∷ 'y' ∷ 'l' ∷ 'e' ∷ []
tag-name nav = 'n' ∷ 'a' ∷ 'v' ∷ []
tag-name main = 'm' ∷ 'a' ∷ 'i' ∷ 'n' ∷ []
tag-name header = 'h' ∷ 'e' ∷ 'a' ∷ 'd' ∷ 'e' ∷ 'r' ∷ []
tag-name footer = 'f' ∷ 'o' ∷ 'o' ∷ 't' ∷ 'e' ∷ 'r' ∷ []
tag-name div = 'd' ∷ 'i' ∷ 'v' ∷ []
tag-name span = 's' ∷ 'p' ∷ 'a' ∷ 'n' ∷ []
tag-name section = 's' ∷ 'e' ∷ 'c' ∷ 't' ∷ 'i' ∷ 'o' ∷ 'n' ∷ []
tag-name aside = 'a' ∷ 's' ∷ 'i' ∷ 'd' ∷ 'e' ∷ []
tag-name article = 'a' ∷ 'r' ∷ 't' ∷ 'i' ∷ 'c' ∷ 'l' ∷ 'e' ∷ []
tag-name h1 = 'h' ∷ '1' ∷ []
tag-name h2 = 'h' ∷ '2' ∷ []
tag-name h3 = 'h' ∷ '3' ∷ []
tag-name h4 = 'h' ∷ '4' ∷ []
tag-name h5 = 'h' ∷ '5' ∷ []
tag-name h6 = 'h' ∷ '6' ∷ []
tag-name p = 'p' ∷ []
tag-name blockquote = 'b' ∷ 'l' ∷ 'o' ∷ 'c' ∷ 'k' ∷ 'q' ∷ 'u' ∷ 'o' ∷ 't' ∷ 'e' ∷ []
tag-name ul = 'u' ∷ 'l' ∷ []
tag-name ol = 'o' ∷ 'l' ∷ []
tag-name li = 'l' ∷ 'i' ∷ []
tag-name pre = 'p' ∷ 'r' ∷ 'e' ∷ []
tag-name code = 'c' ∷ 'o' ∷ 'd' ∷ 'e' ∷ []
tag-name em = 'e' ∷ 'm' ∷ []
tag-name strong = 's' ∷ 't' ∷ 'r' ∷ 'o' ∷ 'n' ∷ 'g' ∷ []
tag-name del = 'd' ∷ 'e' ∷ 'l' ∷ []
tag-name a = 'a' ∷ []
tag-name img = 'i' ∷ 'm' ∷ 'g' ∷ []
tag-name hr = 'h' ∷ 'r' ∷ []
tag-name br = 'b' ∷ 'r' ∷ []
tag-name table = 't' ∷ 'a' ∷ 'b' ∷ 'l' ∷ 'e' ∷ []
tag-name thead = 't' ∷ 'h' ∷ 'e' ∷ 'a' ∷ 'd' ∷ []
tag-name tbody = 't' ∷ 'b' ∷ 'o' ∷ 'd' ∷ 'y' ∷ []
tag-name tr = 't' ∷ 'r' ∷ []
tag-name th = 't' ∷ 'h' ∷ []
tag-name td = 't' ∷ 'd' ∷ []
tag-name sup = 's' ∷ 'u' ∷ 'p' ∷ []
tag-name input = 'i' ∷ 'n' ∷ 'p' ∷ 'u' ∷ 't' ∷ []
tag-name sub = 's' ∷ 'u' ∷ 'b' ∷ []
tag-name kbd = 'k' ∷ 'b' ∷ 'd' ∷ []
tag-name dl = 'd' ∷ 'l' ∷ []
tag-name dt = 'd' ∷ 't' ∷ []
tag-name dd = 'd' ∷ 'd' ∷ []
tag-name details = 'd' ∷ 'e' ∷ 't' ∷ 'a' ∷ 'i' ∷ 'l' ∷ 's' ∷ []
tag-name summary = 's' ∷ 'u' ∷ 'm' ∷ 'm' ∷ 'a' ∷ 'r' ∷ 'y' ∷ []

data Name : Set where
  href src alt class id start type align checked disabled lang charset rel
    name content title-attribute : Name
  scope aria-label : Name

attribute-name : Name → List Char
attribute-name href = 'h' ∷ 'r' ∷ 'e' ∷ 'f' ∷ []
attribute-name src = 's' ∷ 'r' ∷ 'c' ∷ []
attribute-name alt = 'a' ∷ 'l' ∷ 't' ∷ []
attribute-name class = 'c' ∷ 'l' ∷ 'a' ∷ 's' ∷ 's' ∷ []
attribute-name id = 'i' ∷ 'd' ∷ []
attribute-name start = 's' ∷ 't' ∷ 'a' ∷ 'r' ∷ 't' ∷ []
attribute-name type = 't' ∷ 'y' ∷ 'p' ∷ 'e' ∷ []
attribute-name align = 'a' ∷ 'l' ∷ 'i' ∷ 'g' ∷ 'n' ∷ []
attribute-name checked = 'c' ∷ 'h' ∷ 'e' ∷ 'c' ∷ 'k' ∷ 'e' ∷ 'd' ∷ []
attribute-name disabled = 'd' ∷ 'i' ∷ 's' ∷ 'a' ∷ 'b' ∷ 'l' ∷ 'e' ∷ 'd' ∷ []
attribute-name lang = 'l' ∷ 'a' ∷ 'n' ∷ 'g' ∷ []
attribute-name charset = 'c' ∷ 'h' ∷ 'a' ∷ 'r' ∷ 's' ∷ 'e' ∷ 't' ∷ []
attribute-name rel = 'r' ∷ 'e' ∷ 'l' ∷ []
attribute-name name = 'n' ∷ 'a' ∷ 'm' ∷ 'e' ∷ []
attribute-name content = 'c' ∷ 'o' ∷ 'n' ∷ 't' ∷ 'e' ∷ 'n' ∷ 't' ∷ []
attribute-name title-attribute = 't' ∷ 'i' ∷ 't' ∷ 'l' ∷ 'e' ∷ []
attribute-name scope = 's' ∷ 'c' ∷ 'o' ∷ 'p' ∷ 'e' ∷ []
attribute-name aria-label = 'a' ∷ 'r' ∷ 'i' ∷ 'a' ∷ '-' ∷ 'l' ∷ 'a' ∷ 'b' ∷ 'e' ∷ 'l' ∷ []

record Attribute : Set where
  constructor _≔_
  field
    key : Name
    value : Safe

data Node : Set where
  element : Tag → List Attribute → List Node → Node
  -- An element without content, written `<tag … />`.
  void : Tag → List Attribute → Node
  -- A start tag alone, written `<tag …>`, as HTML writes `input`.
  start-tag : Tag → List Attribute → Node
  -- An end tag alone, for allowlisted raw HTML whose tags Markdown splits.
  end-tag : Tag → Node
  text : Safe → Node
  newline : Node

------------------------------------------------------------------------
-- Tokens and serialization

data Markup : Set where
  open-tag : Tag → Markup        -- "<tag"
  close-tag : Tag → Markup       -- "</tag>"
  attribute-open : Name → Markup -- " name=\""
  attribute-close : Markup       -- "\""
  tag-end : Markup               -- ">"
  void-end : Markup              -- " />"
  line-end : Markup              -- "\n"
  doctype : Markup               -- "<!DOCTYPE html>"

markup-chars : Markup → List Char
markup-chars (open-tag t) = '<' ∷ tag-name t
markup-chars (close-tag t) = '<' ∷ '/' ∷ tag-name t ++ '>' ∷ []
markup-chars (attribute-open n) = ' ' ∷ attribute-name n ++ '=' ∷ '"' ∷ []
markup-chars attribute-close = '"' ∷ []
markup-chars tag-end = '>' ∷ []
markup-chars void-end = ' ' ∷ '/' ∷ '>' ∷ []
markup-chars line-end = '\n' ∷ []
markup-chars doctype =
  '<' ∷ '!' ∷ 'D' ∷ 'O' ∷ 'C' ∷ 'T' ∷ 'Y' ∷ 'P' ∷ 'E' ∷ ' ' ∷ 'h' ∷ 't' ∷ 'm' ∷ 'l' ∷ '>' ∷ []

data Token : Set where
  markup : Markup → Token
  escaped-text : Safe → Token

token-chars : Token → List Char
token-chars (markup m) = markup-chars m
token-chars (escaped-text s) = Safe.chars s

attribute-tokens : List Attribute → List Token
attribute-tokens [] = []
attribute-tokens ((n ≔ v) ∷ as) =
  markup (attribute-open n) ∷ escaped-text v ∷ markup attribute-close ∷
  attribute-tokens as

node-tokens : Node → List Token
nodes-tokens : List Node → List Token

node-tokens (element t as cs) =
  markup (open-tag t) ∷ attribute-tokens as ++
  markup tag-end ∷ nodes-tokens cs ++ markup (close-tag t) ∷ []
node-tokens (void t as) =
  markup (open-tag t) ∷ attribute-tokens as ++ markup void-end ∷ []
node-tokens (start-tag t as) =
  markup (open-tag t) ∷ attribute-tokens as ++ markup tag-end ∷ []
node-tokens (end-tag t) = markup (close-tag t) ∷ []
node-tokens (text s) = escaped-text s ∷ []
node-tokens newline = markup line-end ∷ []

nodes-tokens [] = []
nodes-tokens (n ∷ ns) = node-tokens n ++ nodes-tokens ns

-- The characters of a token list. Serialization is defined through it,
-- so the output is exactly the fixed markup and the escaped content of the
-- tokens, in order.
flatten : List Token → List Char
flatten = concat-map token-chars

serialize : List Node → List Char
serialize ns = flatten (nodes-tokens ns)

-- A whole page: the doctype, then the tree.
serialize-page : List Node → List Char
serialize-page ns = flatten (markup doctype ∷ markup line-end ∷ nodes-tokens ns)

------------------------------------------------------------------------
-- Link destinations

private
  lower-prefix : List Char → List Char → Bool
  lower-prefix [] _ = true
  lower-prefix (c ∷ cs) [] = false
  lower-prefix (c ∷ cs) (d ∷ ds) = (to-lower d ==ᶜ c) ∧ lower-prefix cs ds

  skip-blanks : List Char → List Char
  skip-blanks [] = []
  skip-blanks (c ∷ cs) with is-blank c
  ... | true = skip-blanks cs
  ... | false = c ∷ cs

-- A destination whose scheme runs script or embeds a document.
dangerous : List Char → Bool
dangerous u =
  lower-prefix ('j' ∷ 'a' ∷ 'v' ∷ 'a' ∷ 's' ∷ 'c' ∷ 'r' ∷ 'i' ∷ 'p' ∷ 't' ∷ ':' ∷ []) v ∨
  lower-prefix ('v' ∷ 'b' ∷ 's' ∷ 'c' ∷ 'r' ∷ 'i' ∷ 'p' ∷ 't' ∷ ':' ∷ []) v ∨
  lower-prefix ('d' ∷ 'a' ∷ 't' ∷ 'a' ∷ ':' ∷ []) v
  where
  v : List Char
  v = skip-blanks u

private
  keep : List Char → Bool → List Char
  keep u true = []
  keep u false = u

-- A dangerous destination becomes empty.
sanitize : List Char → List Char
sanitize u = keep u (dangerous u)

sanitize-safe : ∀ u → dangerous (sanitize u) ≡ false
sanitize-safe u = kept (dangerous u) refl
  where
  kept : ∀ b → dangerous u ≡ b → dangerous (keep u b) ≡ false
  kept true _ = refl
  kept false same = same

-- An attribute holding a destination.
url : Name → List Char → Attribute
url n u = n ≔ text-of (sanitize u)

------------------------------------------------------------------------
-- Examples

serialize-example :
  serialize (element p ((class ≔ text-of ('x' ∷ '"' ∷ [])) ∷ [])
               (text (text-of ('<' ∷ 'b' ∷ '>' ∷ [])) ∷ []) ∷ []) ≡
  '<' ∷ 'p' ∷ ' ' ∷ 'c' ∷ 'l' ∷ 'a' ∷ 's' ∷ 's' ∷ '=' ∷ '"' ∷
  'x' ∷ '&' ∷ 'q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷ '"' ∷ '>' ∷
  '&' ∷ 'l' ∷ 't' ∷ ';' ∷ 'b' ∷ '&' ∷ 'g' ∷ 't' ∷ ';' ∷
  '<' ∷ '/' ∷ 'p' ∷ '>' ∷ []
serialize-example = refl

script-removed : sanitize (' ' ∷ 'J' ∷ 'a' ∷ 'v' ∷ 'a' ∷ 'S' ∷ 'c' ∷ 'r' ∷ 'i' ∷ 'p' ∷ 't' ∷ ':' ∷ 'x' ∷ []) ≡ []
script-removed = refl
