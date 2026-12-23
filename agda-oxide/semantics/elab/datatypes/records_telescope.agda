{-# OPTIONS --safe --without-K #-}

module records_telescope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-identity : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identity [] = refl
++-identity (x ∷ xs) rewrite ++-identity xs = refl

++-assoc : ∀ {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- A record body read in order. A member waits until the next field block,
-- which elaborates all that wait for the fields after them.
data Declaration (A : Set) : Set where
  field-block : Declaration A
  member : A → Declaration A

record Progress (A : Set) : Set where
  constructor progress
  field
    elaborated waiting : List A

open Progress using (elaborated; waiting)

read : ∀ {A : Set} → Progress A → List (Declaration A) → Progress A
read p [] = p
read (progress done wait) (field-block ∷ rest) =
  read (progress (done ++ wait) []) rest
read (progress done wait) (member m ∷ rest) =
  read (progress done (wait ++ (m ∷ []))) rest

members : ∀ {A : Set} → List (Declaration A) → List A
members [] = []
members (field-block ∷ rest) = members rest
members (member m ∷ rest) = m ∷ members rest

seen : ∀ {A : Set} → Progress A → List A
seen p = elaborated p ++ waiting p

-- No member is lost, repeated or reordered.
read-members : ∀ {A : Set} (p : Progress A) ds →
  seen (read p ds) ≡ seen p ++ members ds
read-members p [] rewrite ++-identity (seen p) = refl
read-members (progress done wait) (field-block ∷ rest)
  rewrite read-members (progress (done ++ wait) []) rest
        | ++-identity (done ++ wait) = refl
read-members (progress done wait) (member m ∷ rest)
  rewrite read-members (progress done (wait ++ (m ∷ []))) rest
        | ++-assoc done (wait ++ (m ∷ [])) (members rest)
        | ++-assoc wait (m ∷ []) (members rest)
        | ++-assoc done wait (m ∷ members rest) = refl

-- A final field block sees every earlier member.
nothing-waits : ∀ {A : Set} (p : Progress A) ds →
  waiting (read p (ds ++ (field-block ∷ []))) ≡ []
nothing-waits p [] = refl
nothing-waits (progress done wait) (field-block ∷ rest) =
  nothing-waits (progress (done ++ wait) []) rest
nothing-waits (progress done wait) (member m ∷ rest) =
  nothing-waits (progress done (wait ++ (m ∷ []))) rest
