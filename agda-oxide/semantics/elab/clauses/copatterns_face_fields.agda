{-# OPTIONS --safe --without-K #-}

module copatterns_face_fields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

transport : ∀ {A : Set} (B : A → Set) {x y} → x ≡ y → B x → B y
transport B refl b = b

-- Comparing two records in telescope order. The type of a later field is
-- taken at the first record's earlier fields, so the comparison of those
-- fields must come first.
record Same-Fields {A : Set} {B : A → Set} (r s : Σ A B) : Set where
  constructor _then_
  field
    first : fst r ≡ fst s
    second : transport B first (snd r) ≡ snd s

-- With eta, agreement on every field is agreement of the records.
fields-suffice : ∀ {A : Set} {B : A → Set} (r s : Σ A B) →
  Same-Fields r s → r ≡ s
fields-suffice (a , b) (.a , .b) (refl then refl) = refl

-- No comparison is lost: equal records agree on every field.
fields-needed : ∀ {A : Set} {B : A → Set} {r s : Σ A B} →
  r ≡ s → Same-Fields r s
fields-needed refl = refl then refl

-- A nested record is compared by its own fields in the same way.
nested : ∀ {A C : Set} {B : A → Set} {a : C} (r s : Σ A B) →
  Same-Fields r s → (a , r) ≡ (a , s)
nested r s same with fields-suffice r s same
... | refl = refl
