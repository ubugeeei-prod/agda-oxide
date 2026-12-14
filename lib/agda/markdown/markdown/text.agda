{-# OPTIONS --safe --without-K #-}

-- Character classes and text transformations that CommonMark defines on
-- plain characters: Unicode whitespace and punctuation, backslash escapes
-- and character references, link label normalization, and the percent
-- encoding of link destinations.
module markdown.text where

open import Agda.Builtin.Char using (Char; primNatToChar)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_)
open import prelude.char using (_==ᶜ_; primCharToNat; is-alphanumeric; is-digit; is-punctuation)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; concat-map)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.logic using (_×_; _,_)
open import prelude.nat using (ℕ; zero; suc; _+_; _*_; _∸_; _<ᵇ_; _≤ᵇ_)
open import Agda.Builtin.Nat using (div-helper; mod-helper)
open import markdown.entities using (named)

private
  code : Char → ℕ
  code = primCharToNat

  between : ℕ → ℕ → Char → Bool
  between lo hi c = (lo ≤ᵇ code c) ∧ (code c ≤ᵇ hi)

-- Unicode whitespace: the space separators and tab, line feed, form feed
-- and carriage return.
unicode-space : Char → Bool
unicode-space c =
  (c ==ᶜ ' ') ∨ (c ==ᶜ '\t') ∨ (c ==ᶜ '\n') ∨ (c ==ᶜ '\f') ∨ (c ==ᶜ '\r') ∨
  (code c ==ᴺ 160) ∨ (code c ==ᴺ 5760) ∨ between 8192 8202 c ∨
  (code c ==ᴺ 8239) ∨ (code c ==ᴺ 8287) ∨ (code c ==ᴺ 12288)
  where
  _==ᴺ_ : ℕ → ℕ → Bool
  m ==ᴺ n = prelude.nat._==ℕ_ m n

-- Unicode punctuation, for the purposes of emphasis: ASCII punctuation and
-- the general punctuation and symbol blocks. This approximates the Unicode
-- categories P and S by ranges.
unicode-punctuation : Char → Bool
unicode-punctuation c =
  is-punctuation c ∨ between 161 191 c ∨ (code c ==ᴺ 215) ∨ (code c ==ᴺ 247) ∨
  between 8208 8231 c ∨ between 8240 8286 c ∨ between 8352 8399 c ∨
  between 8448 8527 c ∨ between 8592 9215 c ∨ between 9472 10175 c ∨
  between 10176 11263 c ∨ between 11776 11903 c ∨ between 12289 12351 c ∨
  between 65281 65295 c ∨ between 65306 65312 c ∨ between 65339 65344 c ∨
  between 65371 65381 c
  where
  _==ᴺ_ : ℕ → ℕ → Bool
  m ==ᴺ n = prelude.nat._==ℕ_ m n

------------------------------------------------------------------------
-- Backslash escapes and character references

private
  hex-value : Char → Maybe ℕ
  hex-value c with is-digit c | between 97 102 c | between 65 70 c
  ... | true | _ | _ = just (code c ∸ 48)
  ... | false | true | _ = just (code c ∸ 87)
  ... | false | false | true = just (code c ∸ 55)
  ... | false | false | false = nothing

  decimal : Char → Maybe ℕ
  decimal c with is-digit c
  ... | true = just (code c ∸ 48)
  ... | false = nothing

  -- An invalid or zero code point becomes U+FFFD.
  checked : ℕ → Char
  valid : ℕ → Bool → Char
  checked n =
    valid n (not (n ≤ᵇ 0) ∧ (n ≤ᵇ 1114111) ∧ not ((55296 ≤ᵇ n) ∧ (n ≤ᵇ 57343)))
  valid n true = primNatToChar n
  valid n false = primNatToChar 65533

  -- At most `limit` digits of one base, then `;`.
  number : ℕ → (Char → Maybe ℕ) → ℕ → ℕ → ℕ → List Char → Maybe (ℕ × List Char)
  number-step : ℕ → (Char → Maybe ℕ) → ℕ → ℕ → ℕ → Char → List Char → Maybe ℕ →
    Maybe (ℕ × List Char)
  more : ℕ → (Char → Maybe ℕ) → ℕ → ℕ → ℕ → List Char → Bool → Maybe (ℕ × List Char)
  ends : ℕ → List Char → Bool → Maybe (ℕ × List Char)
  number base value limit count n [] = nothing
  number base value limit count n (c ∷ cs) =
    number-step base value limit count n c cs (value c)
  number-step base value limit count n c cs (just d) =
    more base value limit (suc count) (n * base + d) cs (count <ᵇ limit)
  number-step base value limit count n c cs nothing =
    ends n cs (not (count ≤ᵇ 0) ∧ (c ==ᶜ ';'))
  more base value limit count n cs true = number base value limit count n cs
  more base value limit count n cs false = nothing
  ends n cs true = just (n , cs)
  ends n cs false = nothing

  numeric : List Char → Maybe (List Char × List Char)
  numeric-from : Maybe (ℕ × List Char) → Maybe (List Char × List Char)
  hex-or-decimal : Char → List Char → Bool → Maybe (List Char × List Char)
  numeric [] = nothing
  numeric (x ∷ ds) = hex-or-decimal x ds ((x ==ᶜ 'x') ∨ (x ==ᶜ 'X'))
  hex-or-decimal x ds true = numeric-from (number 16 hex-value 6 0 0 ds)
  hex-or-decimal x ds false = numeric-from (number 10 decimal 7 0 0 (x ∷ ds))
  numeric-from (just (n , rest)) = just (checked n ∷ [] , rest)
  numeric-from nothing = nothing

  name-chars : List Char → List Char → Maybe (List Char × List Char)
  name-step : List Char → Char → List Char → Bool → Bool → Maybe (List Char × List Char)
  name-chars acc [] = nothing
  name-chars acc (c ∷ cs) = name-step acc c cs (is-alphanumeric c) (c ==ᶜ ';')
  name-step acc c cs true _ = name-chars (c ∷ acc) cs
  name-step [] c cs false _ = nothing
  name-step acc@(_ ∷ _) c cs false true = just (reverse acc , cs)
  name-step acc@(_ ∷ _) c cs false false = nothing

  named-from : Maybe (List Char × List Char) → Maybe (List Char × List Char)
  lookup-name : List Char → Maybe (List Char) → Maybe (List Char × List Char)
  named-from (just (name , rest)) = lookup-name rest (named name)
  named-from nothing = nothing
  lookup-name rest (just value) = just (value , rest)
  lookup-name rest nothing = nothing

-- A character reference after `&`: the characters it stands for and the
-- rest. `&#` takes 1 to 7 decimal digits, `&#x` 1 to 6 hexadecimal ones.
reference : List Char → Maybe (List Char × List Char)
reference ('#' ∷ cs) = numeric cs
reference cs = named-from (name-chars [] cs)

-- Backslash escapes and character references resolved, as in link
-- destinations and titles.
unescape : List Char → List Char
unescape cs = go (suc (length cs)) cs
  where
  go : ℕ → List Char → List Char
  step : ℕ → Char → List Char → Bool → Bool → List Char
  backslash : ℕ → List Char → List Char
  escaped : ℕ → Char → List Char → Bool → List Char
  amp : ℕ → List Char → Maybe (List Char × List Char) → List Char
  go zero cs = cs
  go (suc f) [] = []
  go (suc f) (c ∷ cs) = step f c cs (c ==ᶜ '\\') (c ==ᶜ '&')
  step f c cs true _ = backslash f cs
  step f c cs false true = amp f cs (reference cs)
  step f c cs false false = c ∷ go f cs
  backslash f [] = '\\' ∷ []
  backslash f (d ∷ ds) = escaped f d ds (is-punctuation d)
  escaped f d ds true = d ∷ go f ds
  escaped f d ds false = '\\' ∷ go f (d ∷ ds)
  amp f cs (just (v , rest)) = v ++ go f rest
  amp f cs nothing = '&' ∷ go f cs

-- Character references resolved, as in the text of raw HTML.
decode-references : List Char → List Char
decode-references cs = go (suc (length cs)) cs
  where
  go : ℕ → List Char → List Char
  step : ℕ → Char → List Char → Bool → List Char
  amp : ℕ → List Char → Maybe (List Char × List Char) → List Char
  go zero cs = cs
  go (suc f) [] = []
  go (suc f) (c ∷ cs) = step f c cs (c ==ᶜ '&')
  step f c cs true = amp f cs (reference cs)
  step f c cs false = c ∷ go f cs
  amp f cs (just (v , rest)) = v ++ go f rest
  amp f cs nothing = '&' ∷ go f cs

------------------------------------------------------------------------
-- Link labels

-- Unicode case folding for the scripts that labels commonly use: ASCII,
-- Latin-1, Greek and Cyrillic capitals, with `ß` and `ẞ` folded to `ss`.
fold : Char → List Char
fold c with between 65 90 c ∨ (between 192 222 c ∧ not (code c ==ᴺ 215)) ∨
            between 913 937 c ∨ between 1040 1071 c | between 1024 1039 c |
            (code c ==ᴺ 223) ∨ (code c ==ᴺ 7838)
  where
  _==ᴺ_ : ℕ → ℕ → Bool
  m ==ᴺ n = prelude.nat._==ℕ_ m n
... | true | _ | _ = primNatToChar (code c + 32) ∷ []
... | false | true | _ = primNatToChar (code c + 80) ∷ []
... | false | false | true = 's' ∷ 's' ∷ []
... | false | false | false = c ∷ []

-- The matching form of a label: case folded, with each run of whitespace a
-- single space and none at either end.
normalize : List Char → List Char
normalize cs = go true cs
  where
  -- `start` holds while no non-space has been emitted or after a space
  -- that is still pending.
  go : Bool → List Char → List Char
  step : Bool → Char → List Char → Bool → List Char
  after-space : List Char → List Char
  go start [] = []
  go start (c ∷ cs) = step start c cs (unicode-space c)
  step start c cs true = after-space cs
  step start c cs false = fold c ++ go false cs
  after-space [] = []
  after-space (c ∷ cs) with unicode-space c
  ... | true = after-space cs
  ... | false = ' ' ∷ fold c ++ go false cs

trim-start-spaces : List Char → List Char
trim-start-spaces [] = []
trim-start-spaces (c ∷ cs) with unicode-space c
... | true = trim-start-spaces cs
... | false = c ∷ cs

-- The label in matching form, without the leading space a leading run of
-- whitespace leaves.
label : List Char → List Char
label cs = normalize (trim-start-spaces cs)

------------------------------------------------------------------------
-- Link destinations in HTML

private
  hex-digit : ℕ → Char
  hex-digit n with n <ᵇ 10
  ... | true = primNatToChar (48 + n)
  ... | false = primNatToChar (55 + n)

  byte : ℕ → List Char
  byte n = '%' ∷ hex-digit (div-helper 0 15 n 15) ∷ hex-digit (mod-helper 0 15 n 15) ∷ []

  div : ℕ → ℕ → ℕ
  div n d = div-helper 0 (d ∸ 1) n (d ∸ 1)

  mod : ℕ → ℕ → ℕ
  mod n d = mod-helper 0 (d ∸ 1) n (d ∸ 1)

  -- The UTF-8 bytes of a code point, percent encoded.
  utf8 : ℕ → List Char
  utf8 n with n <ᵇ 128 | n <ᵇ 2048 | n <ᵇ 65536
  ... | true | _ | _ = byte n
  ... | false | true | _ = byte (192 + div n 64) ++ byte (128 + mod n 64)
  ... | false | false | true =
    byte (224 + div n 4096) ++ byte (128 + mod (div n 64) 64) ++ byte (128 + mod n 64)
  ... | false | false | false =
    byte (240 + div n 262144) ++ byte (128 + mod (div n 4096) 64) ++
    byte (128 + mod (div n 64) 64) ++ byte (128 + mod n 64)

  safe : Char → Bool
  safe c =
    is-alphanumeric c ∨ (c ==ᶜ '-') ∨ (c ==ᶜ '_') ∨ (c ==ᶜ '.') ∨ (c ==ᶜ '!') ∨
    (c ==ᶜ '~') ∨ (c ==ᶜ '*') ∨ (c ==ᶜ '\'') ∨ (c ==ᶜ '(') ∨ (c ==ᶜ ')') ∨
    (c ==ᶜ ';') ∨ (c ==ᶜ '/') ∨ (c ==ᶜ '?') ∨ (c ==ᶜ ':') ∨ (c ==ᶜ '@') ∨
    (c ==ᶜ '&') ∨ (c ==ᶜ '=') ∨ (c ==ᶜ '+') ∨ (c ==ᶜ '$') ∨ (c ==ᶜ ',') ∨
    (c ==ᶜ '#') ∨ (c ==ᶜ '%')

-- Percent encoding as the CommonMark reference renderer applies it to link
-- destinations: characters outside a safe set become their UTF-8 bytes.
-- An existing `%` is kept.
encode-url : List Char → List Char
encode-url = concat-map one
  where
  one : Char → List Char
  pick : Char → Bool → List Char
  one c = pick c (safe c)
  pick c true = c ∷ []
  pick c false = utf8 (code c)
