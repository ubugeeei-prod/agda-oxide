{-# OPTIONS --without-K #-}
module Example where

open import Agda.Primitive using (Level; _⊔_; lsuc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- Book-style homotopy type theory. --without-K forbids matching that would
-- prove every path equal to refl, so ≡ behaves as a type of paths.

variable
  ℓ ℓ′ : Level
  A B : Set ℓ
  x y z w : A

-- Path induction: to prove P for every path it suffices to prove it for refl.
J : (P : (y : A) → x ≡ y → Set ℓ′) → P x refl → (p : x ≡ y) → P y p
J P d refl = d

-- Every operation below is defined from J alone.
transport : (P : A → Set ℓ′) → x ≡ y → P x → P y
transport {x = x} P p u = J (λ y _ → P y) u p

infixr 30 _∙_
_∙_ : x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q = transport (λ y → x ≡ y) q p

infix 40 _⁻¹
_⁻¹ : x ≡ y → y ≡ x
_⁻¹ {x = x} p = J (λ y _ → y ≡ x) refl p

ap : (f : A → B) → x ≡ y → f x ≡ f y
ap {x = x} f p = J (λ y _ → f x ≡ f y) refl p

-- The dependent version transports along the path in the base.
apd : {P : A → Set ℓ′} (f : (a : A) → P a) (p : x ≡ y) → transport P p (f x) ≡ f y
apd {x = x} {P = P} f p = J (λ y p → transport P p (f x) ≡ f y) refl p

-- Paths form a groupoid, up to higher paths.
∙-unitˡ : (p : x ≡ y) → refl ∙ p ≡ p
∙-unitˡ p = J (λ _ p → refl ∙ p ≡ p) refl p

∙-unitʳ : (p : x ≡ y) → p ∙ refl ≡ p
∙-unitʳ p = refl

∙-invʳ : (p : x ≡ y) → p ∙ p ⁻¹ ≡ refl
∙-invʳ p = J (λ _ p → p ∙ p ⁻¹ ≡ refl) refl p

∙-assoc : (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
∙-assoc p q r = J (λ _ r → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)) refl r

ap-∙ : (f : A → B) (p : x ≡ y) (q : y ≡ z) → ap f (p ∙ q) ≡ ap f p ∙ ap f q
ap-∙ f p q = J (λ _ q → ap f (p ∙ q) ≡ ap f p ∙ ap f q) refl q

-- Homotopy levels.
isContr isProp isSet : Set ℓ → Set ℓ
isContr A = Σ A (λ c → (a : A) → c ≡ a)
isProp  A = (a b : A) → a ≡ b
isSet   A = (a b : A) → isProp (a ≡ b)

-- Based path spaces are contractible, though A itself need not be.
singleton-contr : (a : A) → isContr (Σ A (λ b → a ≡ b))
singleton-contr a = (a , refl) , λ { (b , p) → J (λ b p → (a , refl) ≡ (b , p)) refl p }

contr→prop : isContr A → isProp A
contr→prop (c , h) a b = h a ⁻¹ ∙ h b

-- A proposition is a set. Fix g y = f a y. By apd, g a ∙ p ≡ g b for every
-- p : a ≡ b, so every such p equals the one path g a ⁻¹ ∙ g b.
∙-invˡ : (p : x ≡ y) → p ⁻¹ ∙ p ≡ refl
∙-invˡ p = J (λ _ p → p ⁻¹ ∙ p ≡ refl) refl p

cancelˡ : (r : x ≡ y) (p : y ≡ z) → r ⁻¹ ∙ (r ∙ p) ≡ p
cancelˡ r p = J (λ _ p → r ⁻¹ ∙ (r ∙ p) ≡ p) (∙-invˡ r) p

prop→set : isProp A → isSet A
prop→set {A = A} f a b p q = through p ∙ through q ⁻¹
  where
  g : (y : A) → a ≡ y
  g y = f a y
  through : (p : a ≡ b) → p ≡ g a ⁻¹ ∙ g b
  through p = cancelˡ (g a) p ⁻¹ ∙ ap (λ r → g a ⁻¹ ∙ r) (apd g p)

-- Hedberg's theorem for ℕ: decidable equality makes ℕ a set. A constant
-- endomap on every path type is enough; here it is built from a decision.
data ⊥ : Set where

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : (P → ⊥) → Dec P

suc-inj : {m n : Nat} → suc m ≡ suc n → m ≡ n
suc-inj {m} = ap (λ { zero → m ; (suc k) → k })

_≟_ : (m n : Nat) → Dec (m ≡ n)
zero  ≟ zero  = yes refl
zero  ≟ suc n = no λ p → transport (λ { zero → Nat ; (suc _) → ⊥ }) p zero
suc m ≟ zero  = no λ p → transport (λ { zero → ⊥ ; (suc _) → Nat }) p zero
suc m ≟ suc n with m ≟ n
... | yes p = yes (ap suc p)
... | no ¬p = no λ q → ¬p (suc-inj q)

-- A map on m ≡ n that ignores its argument.
collapse : {m n : Nat} → m ≡ n → m ≡ n
collapse {m} {n} p with m ≟ n
... | yes q = q
... | no ¬q with ¬q p
...   | ()

collapse-const : {m n : Nat} (p q : m ≡ n) → collapse p ≡ collapse q
collapse-const {m} {n} p q with m ≟ n
... | yes r = refl
... | no ¬r with ¬r p
...   | ()

-- Each path p equals collapse refl ⁻¹ ∙ collapse p, and collapse is constant,
-- so any two parallel paths between naturals are equal.
ℕ-isSet : isSet Nat
ℕ-isSet m n p q = recover p ⁻¹ ∙ ap (λ r → collapse refl ⁻¹ ∙ r) (collapse-const p q) ∙ recover q
  where
  recover : (p : m ≡ n) → collapse refl ⁻¹ ∙ collapse p ≡ p
  recover p = J (λ k p → collapse refl ⁻¹ ∙ collapse p ≡ p) (∙-invˡ (collapse refl)) p
