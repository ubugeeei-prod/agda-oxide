{-# OPTIONS --safe --without-K #-}

-- The byte stream in which an evaluator hands a built site to the build
-- task: for each file its path, then its contents, each ended by NUL.
-- Inside a field, `\` is written `\\` and NUL is written `\0`.
-- `decode` inverts `encode` for every file map.
module markdown.file_map where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.char using (_==ᶜ_; ==ᶜ-sound)
open import prelude.equality using (subst; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; ++-assoc; ++-identityʳ)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)

File-map : Set
File-map = List (List Char × List Char)

------------------------------------------------------------------------
-- Encoding

escape-char : Char → Bool → Bool → List Char → List Char
escape-char c true _ rest = '\\' ∷ '\\' ∷ rest
escape-char c false true rest = '\\' ∷ '0' ∷ rest
escape-char c false false rest = c ∷ rest

-- An escaped field followed by `rest`.
escape-onto : List Char → List Char → List Char
escape-onto [] rest = rest
escape-onto (c ∷ cs) rest = escape-char c (c ==ᶜ '\\') (c ==ᶜ '\0') (escape-onto cs rest)

encode : File-map → List Char
encode [] = []
encode ((path , contents) ∷ fs) =
  escape-onto path ('\0' ∷ escape-onto contents ('\0' ∷ encode fs))

------------------------------------------------------------------------
-- Decoding

private
  Result : Set
  Result = Maybe File-map

  map-path : (List Char → List Char) → Result → Result
  map-path f (just ((p , c) ∷ fs)) = just ((f p , c) ∷ fs)
  map-path f r = r

  map-contents : (List Char → List Char) → Result → Result
  map-contents f (just ((p , c) ∷ fs)) = just ((p , f c) ∷ fs)
  map-contents f r = r

  begin-file : Result → Result
  begin-file (just fs) = just (([] , []) ∷ fs)
  begin-file nothing = nothing

  unescape-char : Char → Maybe Char
  unescape-char '\\' = just '\\'
  unescape-char '0' = just '\0'
  unescape-char _ = nothing

  with-char : (Char → Result → Result) → Maybe Char → Result → Result
  with-char f (just c) r = f c r
  with-char f nothing r = nothing

decode : List Char → Result
path : List Char → Result
path-at : Char → List Char → Bool → Bool → Result
contents : List Char → Result
contents-at : Char → List Char → Bool → Bool → Result

decode [] = just []
decode (c ∷ cs) = path-at c cs (c ==ᶜ '\\') (c ==ᶜ '\0')

path [] = nothing
path (c ∷ cs) = path-at c cs (c ==ᶜ '\\') (c ==ᶜ '\0')

path-at c cs false true = contents cs
path-at c cs false false = map-path (c ∷_) (path cs)
path-at c [] true _ = nothing
path-at c (d ∷ cs) true _ =
  with-char (λ e → map-path (e ∷_)) (unescape-char d) (path cs)

contents [] = nothing
contents (c ∷ cs) = contents-at c cs (c ==ᶜ '\\') (c ==ᶜ '\0')

contents-at c cs false true = begin-file (decode cs)
contents-at c cs false false = map-contents (c ∷_) (contents cs)
contents-at c [] true _ = nothing
contents-at c (d ∷ cs) true _ =
  with-char (λ e → map-contents (e ∷_)) (unescape-char d) (contents cs)

------------------------------------------------------------------------
-- Decoding what was encoded

private
  path-identity : ∀ r → r ≡ map-path ([] ++_) r
  path-identity (just ((p , c) ∷ fs)) = refl
  path-identity (just []) = refl
  path-identity nothing = refl

  contents-identity : ∀ r → r ≡ map-contents ([] ++_) r
  contents-identity (just ((p , c) ∷ fs)) = refl
  contents-identity (just []) = refl
  contents-identity nothing = refl

  path-compose : ∀ c p r → map-path (c ∷_) (map-path (p ++_) r) ≡ map-path ((c ∷ p) ++_) r
  path-compose c p (just ((q , d) ∷ fs)) = refl
  path-compose c p (just []) = refl
  path-compose c p nothing = refl

  contents-compose : ∀ c p r →
    map-contents (c ∷_) (map-contents (p ++_) r) ≡ map-contents ((c ∷ p) ++_) r
  contents-compose c p (just ((q , d) ∷ fs)) = refl
  contents-compose c p (just []) = refl
  contents-compose c p nothing = refl

  -- One escaped character, read in either field.
  path-step : ∀ c b d rest → (c ==ᶜ '\\') ≡ b → (c ==ᶜ '\0') ≡ d →
    path (escape-char c b d rest) ≡ map-path (c ∷_) (path rest)
  path-step c true d rest eq _ =
    cong (λ e → map-path (e ∷_) (path rest)) (sym (==ᶜ-sound c '\\' eq))
  path-step c false true rest _ nul =
    cong (λ e → map-path (e ∷_) (path rest)) (sym (==ᶜ-sound c '\0' nul))
  path-step c false false rest eq nul =
    subst (λ b → path-at c rest b (c ==ᶜ '\0') ≡ map-path (c ∷_) (path rest)) (sym eq)
      (subst (λ d → path-at c rest false d ≡ map-path (c ∷_) (path rest)) (sym nul) refl)

  path-lemma : ∀ p rest →
    path (escape-onto p ('\0' ∷ rest)) ≡ map-path (p ++_) (contents rest)
  path-lemma [] rest = path-identity (contents rest)
  path-lemma (c ∷ p) rest =
    trans (path-step c (c ==ᶜ '\\') (c ==ᶜ '\0') (escape-onto p ('\0' ∷ rest)) refl refl)
      (trans (cong (map-path (c ∷_)) (path-lemma p rest))
        (path-compose c p (contents rest)))

  contents-step : ∀ c b d rest → (c ==ᶜ '\\') ≡ b → (c ==ᶜ '\0') ≡ d →
    contents (escape-char c b d rest) ≡ map-contents (c ∷_) (contents rest)
  contents-step c true d rest eq _ =
    cong (λ e → map-contents (e ∷_) (contents rest)) (sym (==ᶜ-sound c '\\' eq))
  contents-step c false true rest _ nul =
    cong (λ e → map-contents (e ∷_) (contents rest)) (sym (==ᶜ-sound c '\0' nul))
  contents-step c false false rest eq nul =
    subst (λ b → contents-at c rest b (c ==ᶜ '\0') ≡ map-contents (c ∷_) (contents rest))
      (sym eq)
      (subst (λ d → contents-at c rest false d ≡ map-contents (c ∷_) (contents rest))
        (sym nul) refl)

  contents-lemma : ∀ p rest →
    contents (escape-onto p ('\0' ∷ rest)) ≡ map-contents (p ++_) (begin-file (decode rest))
  contents-lemma [] rest = contents-identity (begin-file (decode rest))
  contents-lemma (c ∷ p) rest =
    trans (contents-step c (c ==ᶜ '\\') (c ==ᶜ '\0') (escape-onto p ('\0' ∷ rest)) refl refl)
      (trans (cong (map-contents (c ∷_)) (contents-lemma p rest))
        (contents-compose c p (begin-file (decode rest))))

  -- On a non-empty input `decode` reads a path.
  decode-step : ∀ c b d rest → decode (escape-char c b d rest) ≡ path (escape-char c b d rest)
  decode-step c true d rest = refl
  decode-step c false true rest = refl
  decode-step c false false rest = refl

  decode-path : ∀ p rest → decode (escape-onto p ('\0' ∷ rest)) ≡ path (escape-onto p ('\0' ∷ rest))
  decode-path [] rest = refl
  decode-path (c ∷ p) rest =
    decode-step c (c ==ᶜ '\\') (c ==ᶜ '\0') (escape-onto p ('\0' ∷ rest))

-- Decoding gives back every encoded file map.
decode-encode : ∀ fs → decode (encode fs) ≡ just fs
decode-encode [] = refl
decode-encode ((p , c) ∷ fs) =
  trans (decode-path p (escape-onto c ('\0' ∷ encode fs)))
    (trans (path-lemma p (escape-onto c ('\0' ∷ encode fs)))
      (trans (cong (map-path (p ++_)) (contents-lemma c (encode fs)))
        (trans (cong (λ r → map-path (p ++_) (map-contents (c ++_) (begin-file r)))
                 (decode-encode fs))
          (cong₂ (λ a b → just ((a , b) ∷ fs)) (++-identityʳ p) (++-identityʳ c)))))

------------------------------------------------------------------------
-- Examples

encode-example :
  encode ((('a' ∷ []) , ('\\' ∷ '\0' ∷ [])) ∷ []) ≡
  'a' ∷ '\0' ∷ '\\' ∷ '\\' ∷ '\\' ∷ '0' ∷ '\0' ∷ []
encode-example = refl
