{-# OPTIONS --safe --without-K #-}

-- Typed HTML: tags with content models, attributes with value types, and
-- events with payload types. A child that a content model forbids, a child
-- of a void element, an attribute a tag does not have, and an attribute
-- value of the wrong type are all type errors.
module ui.html where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _++ˢ_)
open import prelude.logic using (⊤)

------------------------------------------------------------------------
-- Tags and content models

data Tag : Set where
  div p ul section nav header main footer h1 h2 h3 : Tag
  span button a label code mark input : Tag
  li : Tag

-- The content categories this model distinguishes: flow content, phrasing
-- content (text-level elements), and list items.
data Kind : Set where
  flow phrasing item : Kind

-- Content of kind `k` may stand where kind `s` is expected.
infix 4 _⊑_

data _⊑_ : Kind → Kind → Set where
  instance
    exactly : ∀ {k} → k ⊑ k
    phrasing⊑flow : phrasing ⊑ flow

produces : Tag → Kind
produces div = flow
produces p = flow
produces ul = flow
produces section = flow
produces nav = flow
produces header = flow
produces main = flow
produces footer = flow
produces h1 = flow
produces h2 = flow
produces h3 = flow
produces span = phrasing
produces button = phrasing
produces a = phrasing
produces label = phrasing
produces code = phrasing
produces mark = phrasing
produces input = phrasing
produces li = item

-- What an element may contain: nothing for a void element, or content of
-- one kind.
data Content : Set where
  void : Content
  holds : Kind → Content

content : Tag → Content
content div = holds flow
content section = holds flow
content nav = holds flow
content header = holds flow
content main = holds flow
content footer = holds flow
content li = holds flow
content p = holds phrasing
content h1 = holds phrasing
content h2 = holds phrasing
content h3 = holds phrasing
content span = holds phrasing
content button = holds phrasing
content a = holds phrasing
content label = holds phrasing
content code = holds phrasing
content mark = holds phrasing
content ul = holds item
content input = void

tag-name : Tag → String
tag-name div = "div"
tag-name p = "p"
tag-name ul = "ul"
tag-name section = "section"
tag-name nav = "nav"
tag-name header = "header"
tag-name main = "main"
tag-name footer = "footer"
tag-name h1 = "h1"
tag-name h2 = "h2"
tag-name h3 = "h3"
tag-name span = "span"
tag-name button = "button"
tag-name a = "a"
tag-name label = "label"
tag-name code = "code"
tag-name mark = "mark"
tag-name input = "input"
tag-name li = "li"

-- The tags with a closing tag, each witnessed by a constructor of the same
-- name. `⟨/ div ⟩` therefore only closes an element opened as `div`, and a
-- void element has no closing tag at all.
data Close : Tag → Set where
  div : Close div
  p : Close p
  ul : Close ul
  section : Close section
  nav : Close nav
  header : Close header
  main : Close main
  footer : Close footer
  h1 : Close h1
  h2 : Close h2
  h3 : Close h3
  span : Close span
  button : Close button
  a : Close a
  label : Close label
  code : Close code
  mark : Close mark
  li : Close li

-- The kind of the children a tag holds. A void tag holds none; its entry
-- is never used, because only closable tags take children.
inside : Tag → Kind
inside div = flow
inside section = flow
inside nav = flow
inside header = flow
inside main = flow
inside footer = flow
inside li = flow
inside p = phrasing
inside h1 = phrasing
inside h2 = phrasing
inside h3 = phrasing
inside span = phrasing
inside button = phrasing
inside a = phrasing
inside label = phrasing
inside code = phrasing
inside mark = phrasing
inside ul = item
inside input = phrasing

-- A closable tag holds content of kind `inside`.
data Holds : Content → Kind → Set where
  instance
    holding : ∀ {k} → Holds (holds k) k

holds-inside : ∀ {t} → Close t → Holds (content t) (inside t)
holds-inside div = holding
holds-inside section = holding
holds-inside nav = holding
holds-inside header = holding
holds-inside main = holding
holds-inside footer = holding
holds-inside li = holding
holds-inside p = holding
holds-inside h1 = holding
holds-inside h2 = holding
holds-inside h3 = holding
holds-inside span = holding
holds-inside button = holding
holds-inside a = holding
holds-inside label = holding
holds-inside code = holding
holds-inside mark = holding
holds-inside ul = holding

-- A void element has no content.
data Void : Tag → Set where
  instance
    input-void : Void input

void-content : ∀ {t} → Void t → content t ≡ void
void-content input-void = refl

------------------------------------------------------------------------
-- Attributes

-- Whether a control takes part in sequential focus navigation.
data TabStop : Set where
  in-order skipped : TabStop

data ButtonType : Set where
  push submit reset : ButtonType

data InputType : Set where
  text-input search-input checkbox : InputType

-- Attributes with the type of their values, for the tags that have them.
data Attr : Tag → Set → Set₁ where
  class : ∀ {t} → Attr t String
  id : ∀ {t} → Attr t String
  title : ∀ {t} → Attr t String
  role : ∀ {t} → Attr t String
  hidden : ∀ {t} → Attr t Bool
  tab-index : ∀ {t} → Attr t TabStop
  aria-selected : ∀ {t} → Attr t Bool
  aria-expanded : ∀ {t} → Attr t Bool
  aria-labelledby : ∀ {t} → Attr t String
  data-attr : ∀ {t} → String → Attr t String
  href : Attr a String
  disabled : Attr button Bool
  button-type : Attr button ButtonType
  input-type : Attr input InputType
  value : Attr input String
  placeholder : Attr input String

attr-name : ∀ {t A} → Attr t A → String
attr-name class = "class"
attr-name id = "id"
attr-name title = "title"
attr-name role = "role"
attr-name hidden = "hidden"
attr-name tab-index = "tabindex"
attr-name aria-selected = "aria-selected"
attr-name aria-expanded = "aria-expanded"
attr-name aria-labelledby = "aria-labelledby"
attr-name (data-attr n) = "data-" ++ˢ n
attr-name href = "href"
attr-name disabled = "disabled"
attr-name button-type = "type"
attr-name input-type = "type"
attr-name value = "value"
attr-name placeholder = "placeholder"

-- A Boolean attribute is present or absent.
presence : Bool → Maybe String
presence true = just ""
presence false = nothing

-- An enumerated ARIA state is the text "true" or "false".
state : Bool → Maybe String
state true = just "true"
state false = just "false"

-- How a value is written into the DOM: present with a text, or absent.
encode : ∀ {t A} → Attr t A → A → Maybe String
encode class v = just v
encode id v = just v
encode title v = just v
encode role v = just v
encode hidden v = presence v
encode tab-index in-order = just "0"
encode tab-index skipped = just "-1"
encode aria-selected v = state v
encode aria-expanded v = state v
encode aria-labelledby v = just v
encode (data-attr _) v = just v
encode href v = just v
encode disabled v = presence v
encode button-type push = just "button"
encode button-type submit = just "submit"
encode button-type reset = just "reset"
encode input-type text-input = just "text"
encode input-type search-input = just "search"
encode input-type checkbox = just "checkbox"
encode value v = just v
encode placeholder v = just v

------------------------------------------------------------------------
-- Events

data Key : Set where
  arrow-left arrow-right home end enter escape other : Key

-- Events with the payload a handler receives.
data Event : Tag → Set → Set₁ where
  click : ∀ {t} → Event t ⊤
  keydown : ∀ {t} → Event t Key
  input-event : Event input String
  focus : ∀ {t} → Event t ⊤

event-name : ∀ {t P} → Event t P → String
event-name click = "click"
event-name keydown = "keydown"
event-name input-event = "input"
event-name focus = "focus"
