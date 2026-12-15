{-# OPTIONS --safe --without-K #-}
module check_cache where
open import Agda.Builtin.Equality using (_≡_; refl)

module SerialAdmission where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc)

  data Entry : Set where
    seen saved : Nat → Entry

  data Finalized : List Entry → Set where
    empty : Finalized []
    saved-head : ∀ {key entries} → Finalized entries → Finalized (saved key ∷ entries)

  data Retires : List Entry → List Entry → Set where
    oldest : ∀ {key rest} → Finalized rest → Retires (seen key ∷ rest) rest
    below : ∀ {before after} (entry : Entry) →
      Retires before after → Retires (entry ∷ before) (entry ∷ after)

  data Retirement (before : List Entry) : Set where
    no-candidate : Finalized before → Retirement before
    removed : (after : List Entry) → Retires before after → Retirement before

  retire : (entries : List Entry) → Retirement entries
  retire [] = no-candidate empty
  retire (entry ∷ rest) with retire rest
  ... | removed kept proof = removed (entry ∷ kept) (below entry proof)
  ... | no-candidate finalized with entry
  ...   | seen key = removed rest (oldest finalized)
  ...   | saved key = no-candidate (saved-head finalized)

  saved-keys : List Entry → List Nat
  saved-keys [] = []
  saved-keys (seen _ ∷ rest) = saved-keys rest
  saved-keys (saved key ∷ rest) = key ∷ saved-keys rest

  with-key : ∀ key {xs ys : List Nat} → xs ≡ ys → (key ∷ xs) ≡ (key ∷ ys)
  with-key key refl = refl

  preserves-saved : ∀ {before after} → Retires before after →
    saved-keys after ≡ saved-keys before
  preserves-saved (oldest _) = refl
  preserves-saved (below (seen _) proof) = preserves-saved proof
  preserves-saved (below (saved key) proof) = with-key key (preserves-saved proof)

  size : List Entry → Nat
  size [] = zero
  size (_ ∷ rest) = suc (size rest)

  same-successor : ∀ {m n} → m ≡ n → suc m ≡ suc n
  same-successor refl = refl

  admits-within-capacity : ∀ {before after} → Retires before after →
    suc (size after) ≡ size before
  admits-within-capacity (oldest _) = refl
  admits-within-capacity (below _ proof) = same-successor (admits-within-capacity proof)
