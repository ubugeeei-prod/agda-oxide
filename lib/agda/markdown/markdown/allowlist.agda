{-# OPTIONS --safe --without-K #-}

-- Raw HTML rebuilt from an allowlist, for documents whose authors are
-- trusted to use a few HTML elements.
--
-- Each tag of the raw text is parsed. A tag whose name and every attribute
-- are on the allowlist becomes a typed `Node`: its name comes from the
-- `Tag` vocabulary and its attribute values are escaped, `href` also
-- sanitized. Comments are dropped. Everything else, text included, is
-- escaped text after its character references are resolved. The output is
-- therefore made of the same fixed markup and escaped content as any other
-- rendered node, so the safety of `markdown.html` covers it unchanged: no
-- script, style, event handler or `javascript:` link can pass.
module markdown.allowlist where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_)
open import prelude.char using (_==ᶜ_; is-alphanumeric; is-alpha; is-blank; to-lower)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; map)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc)
open import markdown.html using
  (Node; start-tag; end-tag; void; Attribute; _≔_; text-of; url; Tag; Name;
   span; sub; sup; kbd; strong; em; code; p; div; ul; ol; li; dl; dt; dd;
   details; summary; table; thead; tbody; tr; th; td; br; a;
   class; id; scope; aria-label; lang; title-attribute; href)
  renaming (text to text-node)
open import markdown.text using (decode-references)

private
  s : String → List Char
  s = primStringToList

  same : List Char → List Char → Bool
  same [] [] = true
  same (x ∷ xs) (y ∷ ys) = (x ==ᶜ y) ∧ same xs ys
  same _ _ = false

  find : ∀ {A : Set} → List Char → List (List Char × A) → Maybe A
  pick : ∀ {A : Set} → List Char → A → List (List Char × A) → Bool → Maybe A
  find n [] = nothing
  find n ((k , v) ∷ kvs) = pick n v kvs (same n k)
  pick n v kvs true = just v
  pick n v kvs false = find n kvs

  tags : List (List Char × Tag)
  tags =
    (s "span" , span) ∷ (s "sub" , sub) ∷ (s "sup" , sup) ∷ (s "kbd" , kbd) ∷
    (s "strong" , strong) ∷ (s "em" , em) ∷ (s "code" , code) ∷ (s "p" , p) ∷
    (s "div" , div) ∷ (s "ul" , ul) ∷ (s "ol" , ol) ∷ (s "li" , li) ∷ (s "dl" , dl) ∷
    (s "dt" , dt) ∷ (s "dd" , dd) ∷ (s "details" , details) ∷ (s "summary" , summary) ∷
    (s "table" , table) ∷ (s "thead" , thead) ∷ (s "tbody" , tbody) ∷ (s "tr" , tr) ∷
    (s "th" , th) ∷ (s "td" , td) ∷ (s "br" , br) ∷ (s "a" , a) ∷ []

  names : List (List Char × Name)
  names =
    (s "class" , class) ∷ (s "id" , id) ∷ (s "scope" , scope) ∷
    (s "aria-label" , aria-label) ∷ (s "lang" , lang) ∷ (s "title" , title-attribute) ∷
    (s "href" , href) ∷ []

  attribute : Name → List Char → Attribute
  attribute href value = url href (decode-references value)
  attribute n value = n ≔ text-of (decode-references value)

  name-char : Char → Bool
  name-char c = is-alphanumeric c ∨ (c ==ᶜ '-') ∨ (c ==ᶜ ':') ∨ (c ==ᶜ '_')

  span-while : (Char → Bool) → List Char → List Char × List Char
  span-while f [] = [] , []
  span-while f (c ∷ cs) = choose (f c)
    where
    choose : Bool → List Char × List Char
    choose true = add (span-while f cs)
      where
      add : List Char × List Char → List Char × List Char
      add (xs , ys) = c ∷ xs , ys
    choose false = [] , c ∷ cs

  skip-blanks : List Char → List Char
  skip-blanks cs = rest (span-while (λ c → is-blank c ∨ (c ==ᶜ '\n')) cs)
    where
    rest : List Char × List Char → List Char
    rest (_ , r) = r

  -- The value after `=`: quoted with either quote, or bare.
  value : List Char → Maybe (List Char × List Char)
  value ('"' ∷ cs) = closing (span-while (λ c → not (c ==ᶜ '"')) cs)
    where
    closing : List Char × List Char → Maybe (List Char × List Char)
    closing (v , _ ∷ rest) = just (v , rest)
    closing (v , []) = nothing
  value ('\'' ∷ cs) = closing (span-while (λ c → not (c ==ᶜ '\'')) cs)
    where
    closing : List Char × List Char → Maybe (List Char × List Char)
    closing (v , _ ∷ rest) = just (v , rest)
    closing (v , []) = nothing
  value cs = bare (span-while (λ c → not (is-blank c ∨ (c ==ᶜ '\n') ∨ (c ==ᶜ '>'))) cs)
    where
    bare : List Char × List Char → Maybe (List Char × List Char)
    bare ([] , _) = nothing
    bare (v , rest) = just (v , rest)

  -- The attributes of a tag and the rest after `>`, with whether the tag
  -- closes itself; nothing for a malformed tag or a name off the list.
  Tail : Set
  Tail = List Attribute × Bool × List Char

  attributes : ℕ → List Char → Maybe Tail
  attributes zero cs = nothing
  attributes (suc f) cs = at (skip-blanks cs)
    where
    add : Attribute → Maybe Tail → Maybe Tail
    add x (just (xs , closes , rest)) = just (x ∷ xs , closes , rest)
    add x nothing = nothing
    named : List Char → List Char → Maybe Name → Maybe Tail
    named n rest nothing = nothing
    named n rest (just k) = after (skip-blanks rest)
      where
      after : List Char → Maybe Tail
      after ('=' ∷ more) = from (value (skip-blanks more))
        where
        from : Maybe (List Char × List Char) → Maybe Tail
        from (just (v , rest′)) = add (attribute k v) (attributes f rest′)
        from nothing = nothing
      after more = add (attribute k []) (attributes f more)
    at : List Char → Maybe Tail
    at ('>' ∷ rest) = just ([] , false , rest)
    at ('/' ∷ '>' ∷ rest) = just ([] , true , rest)
    at cs′ = start (span-while name-char cs′)
      where
      start : List Char × List Char → Maybe Tail
      start ([] , _) = nothing
      start (n , rest) = named n rest (find (map to-lower n) names)

  -- After `<!--`, the rest after `-->`.
  comment-end : List Char → Maybe (List Char)
  comment-end [] = nothing
  comment-end ('-' ∷ '-' ∷ '>' ∷ rest) = just rest
  comment-end (_ ∷ cs) = comment-end cs

  -- A tag at the start, after `<`: the node and the rest.
  tag : List Char → Maybe (Maybe Node × List Char)
  tag ('!' ∷ '-' ∷ '-' ∷ cs) = from (comment-end cs)
    where
    from : Maybe (List Char) → Maybe (Maybe Node × List Char)
    from (just rest) = just (nothing , rest)
    from nothing = nothing
  tag ('/' ∷ cs) = closing (span-while name-char cs)
    where
    closing : List Char × List Char → Maybe (Maybe Node × List Char)
    closing (n , rest) = from (find (map to-lower n) tags) (skip-blanks rest)
      where
      from : Maybe Tag → List Char → Maybe (Maybe Node × List Char)
      from (just t) ('>' ∷ more) = just (just (end-tag t) , more)
      from _ _ = nothing
  tag cs = opening (span-while name-char cs)
    where
    opening : List Char × List Char → Maybe (Maybe Node × List Char)
    opening ([] , _) = nothing
    opening (n , rest) = from (find (map to-lower n) tags) (attributes (suc (length rest)) rest)
      where
      from : Maybe Tag → Maybe Tail → Maybe (Maybe Node × List Char)
      from (just br) (just (as , _ , more)) = just (just (void br as) , more)
      from (just t) (just (as , false , more)) = just (just (start-tag t as) , more)
      from (just t) (just (as , true , more)) = just (just (void t as) , more)
      from _ _ = nothing

-- Raw HTML as nodes: allowlisted tags rebuilt, everything else escaped.
allowlisted : List Char → List Node
allowlisted cs = go (suc (length cs)) [] cs
  where
  flush : List Char → List Node → List Node
  flush [] ns = ns
  flush pending@(_ ∷ _) ns = text-node (text-of (decode-references (reverse pending))) ∷ ns
  go : ℕ → List Char → List Char → List Node
  open-angle : ℕ → List Char → List Char → Maybe (Maybe Node × List Char) → List Node
  go zero pending cs = flush (reverse cs ++ pending) []
  go (suc f) pending [] = flush pending []
  go (suc f) pending ('<' ∷ cs) = open-angle f pending cs (tag cs)
  go (suc f) pending (c ∷ cs) = go f (c ∷ pending) cs
  open-angle f pending cs (just (just n , rest)) = flush pending (n ∷ go f [] rest)
  open-angle f pending cs (just (nothing , rest)) = flush pending (go f [] rest)
  open-angle f pending cs nothing = go f ('<' ∷ pending) cs

private
  open import Agda.Builtin.Equality using (_≡_; refl)
  open import markdown.html using (serialize)

  -- Allowlisted tags are rebuilt; a script stays text.
  allowlist-example :
    serialize (allowlisted (s "Ag<span class=\"formula-index\">2</span>O<script>x</script><!-- note --> &amp; <kbd onclick=\"x\">F8</kbd>")) ≡
    s "Ag<span class=\"formula-index\">2</span>O&lt;script&gt;x&lt;/script&gt; &amp; &lt;kbd onclick=&quot;x&quot;&gt;F8</kbd>"
  allowlist-example = refl
