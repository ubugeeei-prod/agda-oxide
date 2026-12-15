{-# OPTIONS --safe --without-K #-}

module kernel where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The checker for elaborated terms infers the type of a variable or an
-- application and checks everything else against an expected type. This is
-- that algorithm for simple types, with a proof that what it infers is
-- derivable.

infixr 5 _⇒_

data Type : Set where
  ι : Type
  _⇒_ : Type → Type → Type

data Term : Set where
  var : ℕ → Term
  _·_ : Term → Term → Term
  ƛ : Type → Term → Term

Context : Set
Context = List Type

infix 5 _⟨_⟩

_⟨_⟩ : Context → ℕ → Maybe Type
[] ⟨ i ⟩ = nothing
(A ∷ Γ) ⟨ zero ⟩ = just A
(A ∷ Γ) ⟨ suc i ⟩ = Γ ⟨ i ⟩

infix 4 _⊢_∶_

data _⊢_∶_ : Context → Term → Type → Set where
  ⊢var : ∀ {Γ i A} → Γ ⟨ i ⟩ ≡ just A → Γ ⊢ var i ∶ A
  ⊢app : ∀ {Γ t u A B} → Γ ⊢ t ∶ A ⇒ B → Γ ⊢ u ∶ A → Γ ⊢ t · u ∶ B
  ⊢lam : ∀ {Γ t A B} → (A ∷ Γ) ⊢ t ∶ B → Γ ⊢ ƛ A t ∶ A ⇒ B

-- Deciding equality of types returns evidence.
_≟_ : (A B : Type) → Maybe (A ≡ B)
ι ≟ ι = just refl
ι ≟ (_ ⇒ _) = nothing
(_ ⇒ _) ≟ ι = nothing
(A ⇒ B) ≟ (C ⇒ D) with A ≟ C | B ≟ D
... | just refl | just refl = just refl
... | just refl | nothing = nothing
... | nothing | _ = nothing

-- Apply a function type to an argument type.
apply : Type → Type → Maybe Type
apply ι A = nothing
apply (A ⇒ B) C with A ≟ C
... | just _ = just B
... | nothing = nothing

infer : Context → Term → Maybe Type
infer Γ (var i) = Γ ⟨ i ⟩
infer Γ (t · u) with infer Γ t | infer Γ u
... | just F | just A = apply F A
... | just F | nothing = nothing
... | nothing | _ = nothing
infer Γ (ƛ A t) with infer (A ∷ Γ) t
... | just B = just (A ⇒ B)
... | nothing = nothing

-- An application type-checks only when the function's domain is the
-- argument's type.
apply-sound : ∀ F A B → apply F A ≡ just B → F ≡ A ⇒ B
apply-sound (C ⇒ D) A B p with C ≟ A
apply-sound (C ⇒ D) .C .D refl | just refl = refl

-- Soundness: an inferred type has a derivation.
sound : ∀ Γ t A → infer Γ t ≡ just A → Γ ⊢ t ∶ A
sound Γ (var i) A p = ⊢var p
sound Γ (t · u) B p with infer Γ t in function | infer Γ u in argument
sound Γ (t · u) B p | just F | just A with apply-sound F A B p
sound Γ (t · u) B p | just .(A ⇒ B) | just A | refl =
  ⊢app (sound Γ t (A ⇒ B) function) (sound Γ u A argument)
sound Γ (ƛ A t) C p with infer (A ∷ Γ) t in body
sound Γ (ƛ A t) .(A ⇒ B) refl | just B = ⊢lam (sound (A ∷ Γ) t B body)

-- The native checker works on dependent types with conversion instead of
-- syntactic equality; that it is sound is not proved here.
