{-# OPTIONS --safe --without-K #-}

module install_manifest where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each entry renders as one line: a kind word followed by its fields.
-- Fields are modelled as opaque words; the implementation separates them
-- with tabs, which paths must not contain.
data Word : Set where
  file-kind block-kind member-kind extension-kind : Word
  field′ : Word

data Entry : Set where
  file : Word → Entry
  block : Word → Word → Entry
  member : Word → Word → List Word → Entry
  extension : Word → Word → Entry

render : Entry → List Word
render (file p) = file-kind ∷ p ∷ []
render (block p c) = block-kind ∷ p ∷ c ∷ []
render (member p k ks) = member-kind ∷ p ∷ k ∷ ks
render (extension c i) = extension-kind ∷ c ∷ i ∷ []

-- Unknown kinds and wrong field counts are rejected.
parse : List Word → Maybe Entry
parse (file-kind ∷ p ∷ []) = just (file p)
parse (block-kind ∷ p ∷ c ∷ []) = just (block p c)
parse (member-kind ∷ p ∷ k ∷ ks) = just (member p k ks)
parse (extension-kind ∷ c ∷ i ∷ []) = just (extension c i)
parse _ = nothing

parse-render : ∀ e → parse (render e) ≡ just e
parse-render (file p) = refl
parse-render (block p c) = refl
parse-render (member p k ks) = refl
parse-render (extension c i) = refl

-- A member needs at least one key.
member-needs-key : ∀ p → parse (member-kind ∷ p ∷ []) ≡ nothing
member-needs-key p = refl
