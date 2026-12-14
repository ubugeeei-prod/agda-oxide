module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Word using (Word64; primWord64ToNat; primWord64FromNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Word64 values are reached through their Nat view.
2³² : Nat
2³² = 4294967296

survives : primWord64ToNat (primWord64FromNat 2³²) ≡ 2³²
survives = refl

-- Addition on words, computed through the Nat view.
_⊕_ : Word64 → Word64 → Word64
a ⊕ b = primWord64FromNat (primWord64ToNat a + primWord64ToNat b)

infixl 6 _⊕_

doubles : primWord64ToNat (primWord64FromNat 2³² ⊕ primWord64FromNat 2³²) ≡ 2 * 2³²
doubles = refl

-- Injectivity of the Nat view is a builtin property.
viaNat : primWord64FromNat (2 * 3) ≡ primWord64FromNat 6
viaNat = primWord64ToNatInjective _ _ refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    zero    = refl
+-comm zero    (suc n) = cong suc (+-comm zero n)
+-comm (suc m) n       = trans (cong suc (+-comm m n)) (sym (+-suc n m))

-- Commutativity transfers from Nat to words.
⊕-comm : ∀ a b → a ⊕ b ≡ b ⊕ a
⊕-comm a b = cong primWord64FromNat (+-comm (primWord64ToNat a) (primWord64ToNat b))

isZero : Word64 → Bool
isZero w = primWord64ToNat w == 0

zero? : isZero (primWord64FromNat 0) ≡ true
zero? = refl
