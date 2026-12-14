{-# OPTIONS --safe --without-K #-}

-- Front matter: `key: value` lines between two `---` lines at the start of
-- a page. `print` and `read` are inverse on valid fields: keys start with a
-- lower-case letter and hold no `:`, values hold no line feed.
module markdown.front_matter where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false; not; _∧_; ∧-true-left; ∧-true-right)
open import prelude.char using (_==ᶜ_; ==ᶜ-sound; is-lower)
open import prelude.equality using (subst; sym; trans; cong; cong₂)
open import prelude.decidable using (yes; no)
open import prelude.string using (_≟ᶜˢ_)
open import prelude.list using (List; []; _∷_; _++_; all; All; ++-assoc; ++-identityʳ)
open import prelude.logic using (_×_; _,_; ⊥; ⊥-elim)
open import prelude.maybe using (Maybe; just; nothing)

Field : Set
Field = List Char × List Char

-- The fields, then the rest of the input.
Result : Set
Result = Maybe (List Field × List Char)

private
  map-key : (List Char → List Char) → Result → Result
  map-key f (just ((k , v) ∷ fs , rest)) = just ((f k , v) ∷ fs , rest)
  map-key f r = r

  map-value : (List Char → List Char) → Result → Result
  map-value f (just ((k , v) ∷ fs , rest)) = just ((k , f v) ∷ fs , rest)
  map-value f r = r

  begin-field : Result → Result
  begin-field (just (fs , rest)) = just (([] , []) ∷ fs , rest)
  begin-field nothing = nothing

-- Reading starts at the beginning of a line inside the front matter.
fields : List Char → Result
fields-at : Char → List Char → Bool → Result
closing : List Char → Result
key : List Char → Result
key-at : Char → List Char → Bool → Result
value-start : List Char → Result
value : List Char → Result
value-at : Char → List Char → Bool → Result

fields [] = nothing
fields (c ∷ cs) = fields-at c cs (c ==ᶜ '-')

fields-at c cs true = closing cs
fields-at c cs false = key-at c cs (c ==ᶜ ':')

closing ('-' ∷ '-' ∷ '\n' ∷ rest) = just ([] , rest)
closing _ = nothing

key [] = nothing
key (c ∷ cs) = key-at c cs (c ==ᶜ ':')

key-at c cs true = value-start cs
key-at c cs false = map-key (c ∷_) (key cs)

value-start (' ' ∷ cs) = value cs
value-start cs = value cs

value [] = nothing
value (c ∷ cs) = value-at c cs (c ==ᶜ '\n')

value-at c cs true = begin-field (fields cs)
value-at c cs false = map-value (c ∷_) (value cs)

-- The front matter of a page and its body. Without an opening `---` line
-- there is none, and the whole input is the body.
read : List Char → List Field × List Char
read-result : List Char → Result → List Field × List Char
read-result cs (just r) = r
read-result cs nothing = [] , '-' ∷ '-' ∷ '-' ∷ '\n' ∷ cs

read ('-' ∷ '-' ∷ '-' ∷ '\n' ∷ cs) = read-result cs (fields cs)
read cs = [] , cs

fence : List Char
fence = '-' ∷ '-' ∷ '-' ∷ '\n' ∷ []

field-line : Field → List Char
field-line (k , v) = k ++ ':' ∷ ' ' ∷ v ++ '\n' ∷ []

field-lines : List Field → List Char
field-lines [] = []
field-lines (f ∷ fs) = field-line f ++ field-lines fs

print : List Field → List Char
print fs = fence ++ field-lines fs ++ fence

lookup : List Char → List Field → Maybe (List Char)
lookup k [] = nothing
lookup k ((k′ , v) ∷ fs) with k ≟ᶜˢ k′
... | yes _ = just v
... | no _ = lookup k fs

------------------------------------------------------------------------
-- Reading what was printed

lacks : Char → List Char → Bool
lacks c = all (λ x → not (x ==ᶜ c))

data Valid : Field → Set where
  valid : ∀ {c k v} → is-lower c ≡ true → lacks ':' (c ∷ k) ≡ true →
    lacks '\n' v ≡ true → Valid (c ∷ k , v)

private
  not-true : ∀ {b} → not b ≡ true → b ≡ false
  not-true {true} ()
  not-true {false} _ = refl

  lower-not-dash : ∀ c → is-lower c ≡ true → (c ==ᶜ '-') ≡ false
  lower-not-dash c lower = decide (c ==ᶜ '-') refl
    where
    decide : ∀ b → (c ==ᶜ '-') ≡ b → b ≡ false
    decide false _ = refl
    decide true same =
      ⊥-elim (absurd (subst (λ d → is-lower d ≡ true) (==ᶜ-sound c '-' same) lower))
      where
      absurd : false ≡ true → ⊥
      absurd ()

  value-identity : ∀ r → r ≡ map-value ([] ++_) r
  value-identity (just ((k , w) ∷ fs , rest)) = refl
  value-identity (just ([] , rest)) = refl
  value-identity nothing = refl

  key-identity : ∀ r → r ≡ map-key ([] ++_) r
  key-identity (just ((k , w) ∷ fs , rest)) = refl
  key-identity (just ([] , rest)) = refl
  key-identity nothing = refl

  -- The value of a field line, then the following lines.
  value-lemma : ∀ v rest → lacks '\n' v ≡ true →
    value (v ++ '\n' ∷ rest) ≡ map-value (v ++_) (begin-field (fields rest))
  value-lemma [] rest p = value-identity (begin-field (fields rest))
  value-lemma (c ∷ v) rest p =
    trans
      (subst (λ b → value-at c (v ++ '\n' ∷ rest) b ≡
                    map-value (c ∷_) (value (v ++ '\n' ∷ rest)))
        (sym (not-true (∧-true-left (not (c ==ᶜ '\n')) p))) refl)
      (trans (cong (map-value (c ∷_)) (value-lemma v rest (∧-true-right (not (c ==ᶜ '\n')) p)))
        (compose (begin-field (fields rest))))
    where
    compose : ∀ r → map-value (c ∷_) (map-value (v ++_) r) ≡ map-value ((c ∷ v) ++_) r
    compose (just ((k , w) ∷ fs , rest′)) = refl
    compose (just ([] , rest′)) = refl
    compose nothing = refl

  key-lemma : ∀ k rest → lacks ':' k ≡ true →
    key (k ++ ':' ∷ rest) ≡ map-key (k ++_) (value-start rest)
  key-lemma [] rest p = key-identity (value-start rest)
  key-lemma (c ∷ k) rest p =
    trans
      (subst (λ b → key-at c (k ++ ':' ∷ rest) b ≡
                    map-key (c ∷_) (key (k ++ ':' ∷ rest)))
        (sym (not-true (∧-true-left (not (c ==ᶜ ':')) p))) refl)
      (trans (cong (map-key (c ∷_)) (key-lemma k rest (∧-true-right (not (c ==ᶜ ':')) p)))
        (compose (value-start rest)))
    where
    compose : ∀ r → map-key (c ∷_) (map-key (k ++_) r) ≡ map-key ((c ∷ k) ++_) r
    compose (just ((k′ , w) ∷ fs , rest′)) = refl
    compose (just ([] , rest′)) = refl
    compose nothing = refl

  cons-field : Field → Result → Result
  cons-field f (just (fs , rest)) = just (f ∷ fs , rest)
  cons-field f nothing = nothing

  line-lemma : ∀ f rest → Valid f →
    fields (field-line f ++ rest) ≡ cons-field f (fields rest)
  line-lemma (c ∷ k , v) rest (valid lower colon newline) =
    trans
      (subst (λ b → fields-at c (field-line′ ++ rest) b ≡ key ((c ∷ field-line′) ++ rest))
        (sym (lower-not-dash c lower)) refl)
      (trans (cong key (++-assoc (c ∷ k) (':' ∷ ' ' ∷ v ++ '\n' ∷ []) rest))
        (trans (key-lemma (c ∷ k) (' ' ∷ (v ++ '\n' ∷ []) ++ rest) colon)
          (trans (cong (map-key ((c ∷ k) ++_))
                   (trans (cong value (++-assoc v ('\n' ∷ []) rest))
                     (value-lemma v rest newline)))
            (combine (fields rest)))))
    where
    field-line′ : List Char
    field-line′ = k ++ ':' ∷ ' ' ∷ v ++ '\n' ∷ []
    combine : ∀ r → map-key ((c ∷ k) ++_) (map-value (v ++_) (begin-field r)) ≡
      cons-field (c ∷ k , v) r
    combine (just (fs , rest′)) =
      cong₂ (λ a b → just ((a , b) ∷ fs , rest′)) (++-identityʳ (c ∷ k)) (++-identityʳ v)
    combine nothing = refl

  lines-lemma : ∀ fs rest → All Valid fs →
    fields (field-lines fs ++ fence ++ rest) ≡ just (fs , rest)
  lines-lemma [] rest [] = refl
  lines-lemma (f ∷ fs) rest (ok ∷ oks) =
    trans (cong fields (++-assoc (field-line f) (field-lines fs) (fence ++ rest)))
      (trans (line-lemma f (field-lines fs ++ fence ++ rest) ok)
        (cong (cons-field f) (lines-lemma fs rest oks)))

-- Reading printed front matter gives back its fields and the body.
read-print : ∀ fs body → All Valid fs → read (print fs ++ body) ≡ (fs , body)
read-print fs body oks =
  cong (read-result ((field-lines fs ++ fence) ++ body))
    (trans (cong fields (++-assoc (field-lines fs) fence body))
      (lines-lemma fs body oks))

------------------------------------------------------------------------
-- Examples

private
  title : List Char
  title = 't' ∷ 'i' ∷ 't' ∷ 'l' ∷ 'e' ∷ []

read-example :
  read ('-' ∷ '-' ∷ '-' ∷ '\n' ∷ title ++ ':' ∷ ' ' ∷ 'H' ∷ 'i' ∷ '\n' ∷
        '-' ∷ '-' ∷ '-' ∷ '\n' ∷ '#' ∷ []) ≡
  ((title , 'H' ∷ 'i' ∷ []) ∷ [] , '#' ∷ [])
read-example = refl
