{-# OPTIONS --safe --without-K #-}

module indices where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

open import index_equations public
  using ( ⊥; ¬_; eta-index; eta-index-β; transport-field; module PairEquality
        ; module Compare; keeps-right; module NestedPoint; module Selected
        ; module NestedField; injectivity; conflict; conflict′; cycle; cycle₂
        ; solution; solution′; injectivity₂; _≤_; evidence-injectivity; Vec; Any
        ; here-injective; z≤n; s≤s; []; _∷_; here )
open import index_fields public
  using ( module DependentWitness; Deletion; module EmptyRecordEndpoint
        ; module FixedEndpoint; module ClosedEndpoint; module IrrelevantField
        ; module WitnessCounterexample; module FieldPositions
        ; module MixedFields )
open import index_unification public
  using ( module Occurs; module Literals; module EtaCycles )

-- A record with eta-equality has a value exactly when each field has one, so
-- one empty field makes the record empty and an absurd pattern may stand for
-- it. A datatype is different: its constructors are looked at, not what they
-- take.
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ using (fst; snd)

-- The index determines k, m and ks through a list constructor and an
-- eta pair. The head and tail remain independent payloads.
module IndexedArgs (Kind : Set) (Term : Kind → ℕ → Set) where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (_+_)

  data Args : ℕ → List (Kind × ℕ) → Set where
    nil : ∀ {n} → Args n []
    cons : ∀ {n k m ks} → Term k (m + n) → Args n ks → Args n ((k , m) ∷ ks)

  module _ {n k m ks} {t u : Term k (m + n)} {ts us : Args n ks} where
    split : cons {m = m} t ts ≡ cons {m = m} u us → (t ≡ u) × (ts ≡ us)
    split refl = refl , refl

    join : (t ≡ u) × (ts ≡ us) → cons {m = m} t ts ≡ cons {m = m} u us
    join (refl , refl) = refl

    rebuild : (p : cons {m = m} t ts ≡ cons {m = m} u us) → join (split p) ≡ p
    rebuild refl = refl

    recover : (q : (t ≡ u) × (ts ≡ us)) → split (join q) ≡ q
    recover (refl , refl) = refl

empty-field₁ : ∀ {A B : Set} → ¬ A → ¬ (A × B)
empty-field₁ ¬a p = ¬a (fst p)

empty-field₂ : ∀ {A B : Set} → ¬ B → ¬ (A × B)
empty-field₂ ¬b p = ¬b (snd p)

-- The rule reaches through records nested in records.
empty-nested : ∀ {A B C : Set} → ¬ C → ¬ (A × (B × C))
empty-nested ¬c = empty-field₂ (empty-field₂ ¬c)

-- The converse: a record whose fields all have values has one.
inhabited : ∀ {A B : Set} → A → B → A × B
inhabited a b = a , b

-- Refining n through the equality makes the record's field empty.
record ZeroOnly (n : ℕ) : Set where
  field
    evidence : n ≡ zero

absurd-before-equality : ∀ {n} → .{{ZeroOnly n}} → n ≡ suc zero → ⊥
absurd-before-equality {{()}} refl

absurd-after-equality : ∀ {n} → n ≡ suc zero → ZeroOnly n → ⊥
absurd-after-equality refl ()

-- Decision 0749. Model an empty datatype and finite eta records with
-- zero or two independent fields. Search the left field first, stopping
-- on an empty field or on exhaustion.
module RecordSearch where
  open import Agda.Builtin.Nat using (_+_)
  open import Agda.Builtin.Unit using (⊤; tt)

  data Shape : Set where
    void unit : Shape
    pair : Shape → Shape → Shape

  Value : Shape → Set
  Value void = ⊥
  Value unit = ⊤
  Value (pair a b) = Value a × Value b

  data Result : Set where
    empty occupied exhausted : Result

  then-check : Result → Result → Result
  then-check empty _ = empty
  then-check exhausted _ = exhausted
  then-check occupied r = r

  search : ℕ → Shape → Result
  search d void = empty
  search d unit = occupied
  search zero (pair a b) = exhausted
  search (suc d) (pair a b) = then-check (search d a) (search d b)

  -- A path to a record whose fields would require one more descent.
  data Beyond : ℕ → Shape → Set where
    limit : ∀ {a b} → Beyond zero (pair a b)
    left : ∀ {d a b} → Beyond d a → Beyond (suc d) (pair a b)
    right : ∀ {d a b} → Beyond d b → Beyond (suc d) (pair a b)

  Evidence : ℕ → Shape → Result → Set
  Evidence d t empty = ¬ Value t
  Evidence d t occupied = Value t
  Evidence d t exhausted = Beyond d t

  combine : ∀ d a b r s → Evidence d a r → Evidence d b s →
    Evidence (suc d) (pair a b) (then-check r s)
  combine d a b empty s no _ = empty-field₁ no
  combine d a b exhausted s path _ = left path
  combine d a b occupied empty _ no = empty-field₂ no
  combine d a b occupied occupied x y = inhabited x y
  combine d a b occupied exhausted _ path = right path

  sound : ∀ d t → Evidence d t (search d t)
  sound d void = λ x → x
  sound d unit = tt
  sound zero (pair a b) = limit
  sound (suc d) (pair a b) =
    combine d a b (search d a) (search d b) (sound d a) (sound d b)

  -- Increasing the budget can only change a previous exhaustion.
  data Refines : Result → Result → Set where
    still-empty : Refines empty empty
    still-occupied : Refines occupied occupied
    resume : ∀ {r} → Refines exhausted r

  refine-pair : ∀ {r r′ s s′} → Refines r r′ → Refines s s′ →
    Refines (then-check r s) (then-check r′ s′)
  refine-pair still-empty _ = still-empty
  refine-pair still-occupied next = next
  refine-pair resume _ = resume

  monotone : ∀ d n t → Refines (search d t) (search (d + n) t)
  monotone d n void = still-empty
  monotone d n unit = still-occupied
  monotone zero n (pair a b) = resume
  monotone (suc d) n (pair a b) =
    refine-pair (monotone d n a) (monotone d n b)

  -- A chain of records with one varying field and one trivial field.
  wrap : ℕ → Shape → Shape
  wrap zero t = t
  wrap (suc n) t = pair (wrap n t) unit

  same : ∀ r → then-check r occupied ≡ r
  same empty = refl
  same occupied = refl
  same exhausted = refl

  -- At any boundary, precisely the remaining search has to decide.
  boundary : ∀ d t → search d (wrap d t) ≡ search zero t
  boundary zero t = refl
  boundary (suc d) t rewrite boundary d t = same (search zero t)

  empty-at-limit : ∀ d → search d (wrap d void) ≡ empty
  empty-at-limit d = boundary d void

  fieldless-at-limit : ∀ d → search d (wrap d unit) ≡ occupied
  fieldless-at-limit d = boundary d unit

  past-limit : ∀ d t → search d (wrap d (pair t unit)) ≡ exhausted
  past-limit d t = boundary d (pair t unit)

  short-circuit : search 1 (pair void (pair unit unit)) ≡ empty
  short-circuit = refl

-- An earlier function interval and a later constructor coordinate can
-- belong to distinct exposed arguments. Both endpoint obligations remain
-- when the second argument is refined.
module ExposedFaces where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Witness {A : Set} (owns : A → Bool) : List A → Set where
    here : ∀ {x xs} → owns x ≡ true → Witness owns (x ∷ xs)
    later : ∀ {x xs} → Witness owns xs → Witness owns (x ∷ xs)

  exposes : {A : Set} → (A → Bool) → List A → Bool
  exposes f [] = false
  exposes f (x ∷ xs) with f x
  ... | true = true
  ... | false = exposes f xs

  sound : ∀ {A} (f : A → Bool) xs → exposes f xs ≡ true → Witness f xs
  sound f [] ()
  sound f (x ∷ xs) eq with f x in test
  ... | true = here test
  ... | false = later (sound f xs eq)

  separate : ∀ {A} (f g : A → Bool) xs →
             exposes f xs ≡ true → exposes g xs ≡ true →
             Σ (Witness f xs) (λ _ → Witness g xs)
  separate f g xs p q = sound f xs p , sound g xs q

  triple : ∀ {A} (f g h : A → Bool) xs →
           exposes f xs ≡ true → exposes g xs ≡ true → exposes h xs ≡ true →
           Σ (Witness f xs) (λ _ → Σ (Witness g xs) (λ _ → Witness h xs))
  triple f g h xs p q r = sound f xs p , separate g h xs q r
