{-# OPTIONS --safe --without-K #-}

-- HTML escaping and what it guarantees.
--
-- `escape` replaces `<`, `>`, `&` and `"` by entity references. Its output
-- is `Escaped`: every character is either one that needs no escaping or
-- part of one of the four entity references. Hence an escaped text holds
-- no `<`, `>` or `"` at all, and every `&` in it starts an entity
-- reference. `unescape` inverts `escape`.
module markdown.escape where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.char using (_==ᶜ_; ==ᶜ-sound)
open import prelude.equality using (cong; cong₂; subst; sym; trans)
open import prelude.list using (List; []; _∷_; _++_; All)
open import prelude.logic using (_×_; _,_)

data Class : Set where
  lt gt amp quot plain : Class

-- The class of a character from its four comparisons, in order.
class-of : Bool → Bool → Bool → Bool → Class
class-of true _ _ _ = lt
class-of false true _ _ = gt
class-of false false true _ = amp
class-of false false false true = quot
class-of false false false false = plain

classify : Char → Class
classify c = class-of (c ==ᶜ '<') (c ==ᶜ '>') (c ==ᶜ '&') (c ==ᶜ '"')

escape-class : Char → Class → List Char → List Char
escape-class c lt rest = '&' ∷ 'l' ∷ 't' ∷ ';' ∷ rest
escape-class c gt rest = '&' ∷ 'g' ∷ 't' ∷ ';' ∷ rest
escape-class c amp rest = '&' ∷ 'a' ∷ 'm' ∷ 'p' ∷ ';' ∷ rest
escape-class c quot rest = '&' ∷ 'q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷ rest
escape-class c plain rest = c ∷ rest

escape : List Char → List Char
escape [] = []
escape (c ∷ cs) = escape-class c (classify c) (escape cs)

------------------------------------------------------------------------
-- Escaped text

data Escaped : List Char → Set where
  [] : Escaped []
  plain : ∀ {c cs} → classify c ≡ plain → Escaped cs → Escaped (c ∷ cs)
  lt : ∀ {cs} → Escaped cs → Escaped ('&' ∷ 'l' ∷ 't' ∷ ';' ∷ cs)
  gt : ∀ {cs} → Escaped cs → Escaped ('&' ∷ 'g' ∷ 't' ∷ ';' ∷ cs)
  amp : ∀ {cs} → Escaped cs → Escaped ('&' ∷ 'a' ∷ 'm' ∷ 'p' ∷ ';' ∷ cs)
  quot : ∀ {cs} → Escaped cs → Escaped ('&' ∷ 'q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷ cs)

private
  escape-class-escaped : ∀ c k {rest} → classify c ≡ k → Escaped rest →
    Escaped (escape-class c k rest)
  escape-class-escaped c lt p e = lt e
  escape-class-escaped c gt p e = gt e
  escape-class-escaped c amp p e = amp e
  escape-class-escaped c quot p e = quot e
  escape-class-escaped c plain p e = plain p e

escape-escaped : ∀ cs → Escaped (escape cs)
escape-escaped [] = []
escape-escaped (c ∷ cs) =
  escape-class-escaped c (classify c) refl (escape-escaped cs)

-- Concatenating escaped texts keeps them escaped.
escaped-++ : ∀ {xs ys} → Escaped xs → Escaped ys → Escaped (xs ++ ys)
escaped-++ [] e = e
escaped-++ (plain p d) e = plain p (escaped-++ d e)
escaped-++ (lt d) e = lt (escaped-++ d e)
escaped-++ (gt d) e = gt (escaped-++ d e)
escaped-++ (amp d) e = amp (escaped-++ d e)
escaped-++ (quot d) e = quot (escaped-++ d e)

------------------------------------------------------------------------
-- What an escaped text cannot contain

-- None of the characters that HTML text or a quoted attribute value treats
-- as markup.
record Inert (c : Char) : Set where
  constructor inert
  field
    not-lt : (c ==ᶜ '<') ≡ false
    not-gt : (c ==ᶜ '>') ≡ false
    not-amp : (c ==ᶜ '&') ≡ false
    not-quot : (c ==ᶜ '"') ≡ false

private
  plain-inert : ∀ a b d e → class-of a b d e ≡ plain →
    (a ≡ false) × (b ≡ false) × (d ≡ false) × (e ≡ false)
  plain-inert true b d e ()
  plain-inert false true d e ()
  plain-inert false false true e ()
  plain-inert false false false true ()
  plain-inert false false false false p = refl , refl , refl , refl

classify-inert : ∀ c → classify c ≡ plain → Inert c
classify-inert c p with plain-inert (c ==ᶜ '<') (c ==ᶜ '>') (c ==ᶜ '&') (c ==ᶜ '"') p
... | a , b , d , e = inert a b d e

-- The names after `&` in the four entity references.
data Entity-name : List Char → Set where
  lt-name : Entity-name ('l' ∷ 't' ∷ ';' ∷ [])
  gt-name : Entity-name ('g' ∷ 't' ∷ ';' ∷ [])
  amp-name : Entity-name ('a' ∷ 'm' ∷ 'p' ∷ ';' ∷ [])
  quot-name : Entity-name ('q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷ [])

-- Inert characters and complete entity references.
data Outside-entities : List Char → Set where
  [] : Outside-entities []
  _∷_ : ∀ {c cs} → Inert c → Outside-entities cs → Outside-entities (c ∷ cs)
  entity : ∀ {name cs} → Entity-name name → Outside-entities cs →
    Outside-entities ('&' ∷ name ++ cs)

-- An escaped text contains no `<`, `>` or `"`, and each `&` in it begins
-- one of the four entity references.
escaped-safe : ∀ {cs} → Escaped cs → Outside-entities cs
escaped-safe [] = []
escaped-safe (plain {c} p e) = classify-inert c p ∷ escaped-safe e
escaped-safe (lt e) = entity lt-name (escaped-safe e)
escaped-safe (gt e) = entity gt-name (escaped-safe e)
escaped-safe (amp e) = entity amp-name (escaped-safe e)
escaped-safe (quot e) = entity quot-name (escaped-safe e)

-- In particular, no `<` survives escaping.
no-lt : ∀ {cs} → Escaped cs → All (λ c → (c ==ᶜ '<') ≡ false) cs
no-lt [] = []
no-lt (plain {c} p e) = Inert.not-lt (classify-inert c p) ∷ no-lt e
no-lt (lt e) = refl ∷ refl ∷ refl ∷ refl ∷ no-lt e
no-lt (gt e) = refl ∷ refl ∷ refl ∷ refl ∷ no-lt e
no-lt (amp e) = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ no-lt e
no-lt (quot e) = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ no-lt e

------------------------------------------------------------------------
-- Unescaping inverts escaping

unescape : List Char → List Char
unescape-at : Bool → Char → List Char → List Char
entity-at : List Char → List Char

unescape [] = []
unescape (c ∷ cs) = unescape-at (c ==ᶜ '&') c cs

unescape-at false c cs = c ∷ unescape cs
unescape-at true c cs = entity-at cs

entity-at ('l' ∷ 't' ∷ ';' ∷ cs) = '<' ∷ unescape cs
entity-at ('g' ∷ 't' ∷ ';' ∷ cs) = '>' ∷ unescape cs
entity-at ('a' ∷ 'm' ∷ 'p' ∷ ';' ∷ cs) = '&' ∷ unescape cs
entity-at ('q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷ cs) = '"' ∷ unescape cs
entity-at cs = '&' ∷ unescape cs

private
  is-lt : ∀ a b d e → class-of a b d e ≡ lt → a ≡ true
  is-lt true b d e p = refl
  is-lt false true d e ()
  is-lt false false true e ()
  is-lt false false false true ()
  is-lt false false false false ()

  is-gt : ∀ a b d e → class-of a b d e ≡ gt → b ≡ true
  is-gt true b d e ()
  is-gt false true d e p = refl
  is-gt false false true e ()
  is-gt false false false true ()
  is-gt false false false false ()

  is-amp : ∀ a b d e → class-of a b d e ≡ amp → d ≡ true
  is-amp true b d e ()
  is-amp false true d e ()
  is-amp false false true e p = refl
  is-amp false false false true ()
  is-amp false false false false ()

  is-quot : ∀ a b d e → class-of a b d e ≡ quot → e ≡ true
  is-quot true b d e ()
  is-quot false true d e ()
  is-quot false false true e ()
  is-quot false false false true p = refl
  is-quot false false false false ()

  restore : ∀ c k cs → classify c ≡ k → unescape (escape cs) ≡ cs →
    unescape (escape-class c k (escape cs)) ≡ c ∷ cs
  restore c lt cs p ih =
    cong₂ _∷_ (sym (==ᶜ-sound c '<' (is-lt (c ==ᶜ '<') (c ==ᶜ '>') (c ==ᶜ '&') (c ==ᶜ '"') p))) ih
  restore c gt cs p ih =
    cong₂ _∷_ (sym (==ᶜ-sound c '>' (is-gt (c ==ᶜ '<') (c ==ᶜ '>') (c ==ᶜ '&') (c ==ᶜ '"') p))) ih
  restore c amp cs p ih =
    cong₂ _∷_ (sym (==ᶜ-sound c '&' (is-amp (c ==ᶜ '<') (c ==ᶜ '>') (c ==ᶜ '&') (c ==ᶜ '"') p))) ih
  restore c quot cs p ih =
    cong₂ _∷_ (sym (==ᶜ-sound c '"' (is-quot (c ==ᶜ '<') (c ==ᶜ '>') (c ==ᶜ '&') (c ==ᶜ '"') p))) ih
  restore c plain cs p ih =
    subst (λ b → unescape-at b c (escape cs) ≡ c ∷ cs)
      (sym (Inert.not-amp (classify-inert c p)))
      (cong (c ∷_) ih)

unescape-escape : ∀ cs → unescape (escape cs) ≡ cs
unescape-escape [] = refl
unescape-escape (c ∷ cs) = restore c (classify c) cs refl (unescape-escape cs)

------------------------------------------------------------------------
-- Examples

escape-example :
  escape ('<' ∷ 'a' ∷ ' ' ∷ '&' ∷ ' ' ∷ '"' ∷ 'b' ∷ '"' ∷ '>' ∷ []) ≡
  '&' ∷ 'l' ∷ 't' ∷ ';' ∷ 'a' ∷ ' ' ∷ '&' ∷ 'a' ∷ 'm' ∷ 'p' ∷ ';' ∷ ' ' ∷
  '&' ∷ 'q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷ 'b' ∷ '&' ∷ 'q' ∷ 'u' ∷ 'o' ∷ 't' ∷ ';' ∷
  '&' ∷ 'g' ∷ 't' ∷ ';' ∷ []
escape-example = refl
