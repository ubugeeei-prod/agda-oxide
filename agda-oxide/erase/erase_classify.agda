{-# OPTIONS --safe --without-K #-}

module erase_classify where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_)
open import erase_ir
  using (Mask; keep; lookup; erased-at; position; Expr; arg; lit; add; ifz; eval; rename)

data Retained (m : Mask) : Expr → Set where
  arg : ∀ {i} → erased-at m i ≡ false → Retained m (arg i)
  lit : ∀ {n} → Retained m (lit n)
  add : ∀ {a b} → Retained m a → Retained m b → Retained m (add a b)
  ifz : ∀ {c z s} → Retained m c → Retained m z → Retained m s →
        Retained m (ifz c z s)

data Same-length : Mask → List Nat → Set where
  nil : Same-length [] []
  cons : ∀ {e m x xs} → Same-length m xs → Same-length (e ∷ m) (x ∷ xs)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
        x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

lookup-kept : ∀ {m xs} i → Same-length m xs → erased-at m i ≡ false →
              lookup xs i ≡ lookup (keep m xs) (position m i)
lookup-kept i nil _ = refl
lookup-kept {false ∷ _} zero (cons _) _ = refl
lookup-kept {true ∷ _} zero (cons _) ()
lookup-kept {true ∷ _} (suc i) (cons same) kept = lookup-kept i same kept
lookup-kept {false ∷ _} (suc i) (cons same) kept = lookup-kept i same kept

choose : Nat → Nat → Nat → Nat
choose zero z _ = z
choose (suc _) _ s = s

choose-cong : ∀ {c c′ z z′ s s′} → c ≡ c′ → z ≡ z′ → s ≡ s′ →
              choose c z s ≡ choose c′ z′ s′
choose-cong refl refl refl = refl

eval-choose : ∀ xs c z s → eval xs (ifz c z s) ≡ choose (eval xs c) (eval xs z) (eval xs s)
eval-choose xs c z s with eval xs c
... | zero = refl
... | suc _ = refl

erase-preserves : ∀ {m xs} e → Same-length m xs → Retained m e →
                  eval xs e ≡ eval (keep m xs) (rename m e)
erase-preserves (arg i) same (arg kept) = lookup-kept i same kept
erase-preserves (lit n) same lit = refl
erase-preserves (add a b) same (add ra rb) =
  cong₂ _+_ (erase-preserves a same ra) (erase-preserves b same rb)
erase-preserves {m} {xs} (ifz c z s) same (ifz rc rz rs) =
  trans (eval-choose xs c z s)
    (trans (choose-cong (erase-preserves c same rc) (erase-preserves z same rz)
                        (erase-preserves s same rs))
           (sym (eval-choose (keep m xs) (rename m c) (rename m z) (rename m s))))
  where
    trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    trans refl q = q
    sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl
