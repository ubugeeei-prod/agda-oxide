{-# OPTIONS --without-K #-}
module Example where

open import Agda.Primitive using (Level; _⊔_; lsuc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)

-- Book-style homotopy type theory. --without-K forbids matching that would
-- prove every path equal to refl, so ≡ behaves as a type of paths.
--
-- Sections: path induction and the operations it defines; the groupoid
-- laws; transport lemmas; paths in pairs; homotopies and equivalences;
-- homotopy levels and their closure under Σ; Hedberg's theorem for ℕ.
-- Function extensionality and univalence are not available here, so
-- closure under Π and equality of types are out of reach (see the
-- Cubical examples for both).

------------------------------------------------------------------------
-- Path induction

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

------------------------------------------------------------------------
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

∙-invˡ : (p : x ≡ y) → p ⁻¹ ∙ p ≡ refl
∙-invˡ p = J (λ _ p → p ⁻¹ ∙ p ≡ refl) refl p

⁻¹-involutive : (p : x ≡ y) → (p ⁻¹) ⁻¹ ≡ p
⁻¹-involutive p = J (λ _ p → (p ⁻¹) ⁻¹ ≡ p) refl p

∙-⁻¹ : (p : x ≡ y) (q : y ≡ z) → (p ∙ q) ⁻¹ ≡ q ⁻¹ ∙ p ⁻¹
∙-⁻¹ p q = J (λ _ q → (p ∙ q) ⁻¹ ≡ q ⁻¹ ∙ p ⁻¹) (∙-unitˡ (p ⁻¹) ⁻¹) q

ap-id : (p : x ≡ y) → ap (λ a → a) p ≡ p
ap-id p = J (λ _ p → ap (λ a → a) p ≡ p) refl p

ap-∘ : {C : Set ℓ} (g : B → C) (f : A → B) (p : x ≡ y) → ap (λ a → g (f a)) p ≡ ap g (ap f p)
ap-∘ g f p = J (λ _ p → ap (λ a → g (f a)) p ≡ ap g (ap f p)) refl p

ap-⁻¹ : (f : A → B) (p : x ≡ y) → ap f (p ⁻¹) ≡ ap f p ⁻¹
ap-⁻¹ f p = J (λ _ p → ap f (p ⁻¹) ≡ ap f p ⁻¹) refl p

------------------------------------------------------------------------
-- Transport

-- Transporting along a composite transports along each part in turn.
transport-∙ : (P : A → Set ℓ′) (p : x ≡ y) (q : y ≡ z) (u : P x) →
              transport P (p ∙ q) u ≡ transport P q (transport P p u)
transport-∙ P p q u = J (λ _ q → transport P (p ∙ q) u ≡ transport P q (transport P p u)) refl q

-- In a constant family, transport does nothing.
transport-const : (p : x ≡ y) (b : B) → transport (λ _ → B) p b ≡ b
transport-const p b = J (λ _ p → transport (λ _ → _) p b ≡ b) refl p

-- Transport in a family pulled back along f is transport along ap f.
transport-ap : (P : B → Set ℓ′) (f : A → B) (p : x ≡ y) (u : P (f x)) →
               transport (λ a → P (f a)) p u ≡ transport P (ap f p) u
transport-ap P f p u = J (λ _ p → transport (λ a → P (f a)) p u ≡ transport P (ap f p) u) refl p

-- Transport in a path family composes with the path.
transport-path : (a : A) (p : x ≡ y) (q : a ≡ x) → transport (λ y → a ≡ y) p q ≡ q ∙ p
transport-path a p q = refl

------------------------------------------------------------------------
-- Paths in pairs

-- A path in a Σ-type is a path in the base and a path over it.
pair-≡ : {P : A → Set ℓ′} {a a′ : A} {b : P a} {b′ : P a′} →
         (p : a ≡ a′) → transport P p b ≡ b′ → (a , b) ≡ (a′ , b′)
pair-≡ {P = P} {a = a} {b = b} p q =
  J (λ a′ p → (b′ : P a′) → transport P p b ≡ b′ → (a , b) ≡ (a′ , b′))
    (λ b′ q → ap (λ c → (a , c)) q) p _ q

-- Its projections recover the base path.
ap-fst-pair : {P : A → Set ℓ′} {a a′ : A} {b : P a} (p : a ≡ a′) →
              ap fst (pair-≡ {P = P} {b = b} p refl) ≡ p
ap-fst-pair p = J (λ _ p → ap fst (pair-≡ p refl) ≡ p) refl p

------------------------------------------------------------------------
-- Homotopies and equivalences

infix 4 _∼_
_∼_ : {P : A → Set ℓ′} → ((a : A) → P a) → ((a : A) → P a) → Set _
f ∼ g = ∀ a → f a ≡ g a

-- Homotopies are natural: a square of paths commutes.
naturality : {f g : A → B} (H : f ∼ g) (p : x ≡ y) → H x ∙ ap g p ≡ ap f p ∙ H y
naturality {x = x} H p = J (λ y p → H x ∙ ap _ p ≡ ap _ p ∙ H y) (∙-unitˡ (H x) ⁻¹) p

-- A quasi-inverse undoes a map on both sides.
record qinv {A : Set ℓ} {B : Set ℓ′} (f : A → B) : Set (ℓ ⊔ ℓ′) where
  constructor quasi
  field
    inverse : B → A
    section : (λ b → f (inverse b)) ∼ (λ b → b)
    retract : (λ a → inverse (f a)) ∼ (λ a → a)

-- An equivalence has a left and a right inverse, possibly different.
-- Unlike qinv, this is a proposition (with function extensionality).
record isEquiv {A : Set ℓ} {B : Set ℓ′} (f : A → B) : Set (ℓ ⊔ ℓ′) where
  constructor biinv
  field
    right  : B → A
    right∼ : (λ b → f (right b)) ∼ (λ b → b)
    left   : B → A
    left∼  : (λ a → left (f a)) ∼ (λ a → a)

infix 4 _≃_
_≃_ : Set ℓ → Set ℓ′ → Set (ℓ ⊔ ℓ′)
A ≃ B = Σ (A → B) isEquiv

qinv→isEquiv : {f : A → B} → qinv f → isEquiv f
qinv→isEquiv (quasi g s r) = biinv g s g r

-- With both inverses, the right one is also a left inverse:
-- right (f a) ≡ left (f (right (f a))) ≡ left (f a) ≡ a.
isEquiv→qinv : {f : A → B} → isEquiv f → qinv f
isEquiv→qinv {f = f} (biinv g s h r) = quasi g s λ a →
  r (g (f a)) ⁻¹ ∙ ap h (s (f a)) ∙ r a

-- The fibre of f over b: the points that f sends to b.
fiber : (f : A → B) → B → Set _
fiber {A = A} f b = Σ A (λ a → f a ≡ b)

-- The identity is an equivalence, and equivalences compose.
id-equiv : A ≃ A
id-equiv = (λ a → a) , biinv (λ a → a) (λ _ → refl) (λ a → a) (λ _ → refl)

∘-equiv : {C : Set ℓ} → A ≃ B → B ≃ C → A ≃ C
∘-equiv (f , biinv g s h r) (f′ , biinv g′ s′ h′ r′) =
  (λ a → f′ (f a)) ,
  biinv (λ c → g (g′ c)) (λ c → ap f′ (s (g′ c)) ∙ s′ c)
        (λ c → h (h′ c)) (λ a → ap h (r′ (f a)) ∙ r a)

-- Paths in a product are pairs of paths.
×-paths : {a a′ : A} {b b′ : B} → ((a , b) ≡ (a′ , b′)) ≃ Σ (a ≡ a′) (λ _ → b ≡ b′)
×-paths {A = A} {B = B} = to , qinv→isEquiv (quasi from to-from from-to)
  where
    to : {a a′ : A} {b b′ : B} → (a , b) ≡ (a′ , b′) → Σ (a ≡ a′) (λ _ → b ≡ b′)
    to p = ap fst p , ap snd p
    from : {a a′ : A} {b b′ : B} → Σ (a ≡ a′) (λ _ → b ≡ b′) → (a , b) ≡ (a′ , b′)
    from (p , q) = J (λ a′ _ → (_ , _) ≡ (a′ , _)) (ap (λ c → (_ , c)) q) p
    to-from : {a a′ : A} {b b′ : B} (pq : Σ (a ≡ a′) (λ _ → b ≡ b′)) → to (from pq) ≡ pq
    to-from (p , q) = J (λ a′ p → to (from (p , q)) ≡ (p , q))
                        (J (λ b′ q → to (from (refl , q)) ≡ (refl , q)) refl q) p
    from-to : {a a′ : A} {b b′ : B} (p : (a , b) ≡ (a′ , b′)) → from (to p) ≡ p
    from-to p = J (λ _ p → from (to p) ≡ p) refl p

------------------------------------------------------------------------
-- Homotopy levels.
isContr isProp isSet : Set ℓ → Set ℓ
isContr A = Σ A (λ c → (a : A) → c ≡ a)
isProp  A = (a b : A) → a ≡ b
isSet   A = (a b : A) → isProp (a ≡ b)

-- Based path spaces are contractible, though A itself need not be.
singleton-contr : (a : A) → isContr (Σ A (λ b → a ≡ b))
singleton-contr a = (a , refl) , λ { (b , p) → J (λ b p → (a , refl) ≡ (b , p)) refl p }

-- The fibres of the identity are contractible: the identity is an
-- equivalence in the sense of contractible fibres too.
id-fibers-contr : (b : A) → isContr (fiber (λ a → a) b)
id-fibers-contr b = (b , refl) , λ { (a , p) →
  J (λ a q → (b , refl) ≡ (a , q ⁻¹)) refl (p ⁻¹) ∙ ap (λ r → (a , r)) (⁻¹-involutive p) }

contr→prop : isContr A → isProp A
contr→prop (c , h) a b = h a ⁻¹ ∙ h b

-- A proposition is a set. Fix g y = f a y. By apd, g a ∙ p ≡ g b for every
-- p : a ≡ b, so every such p equals the one path g a ⁻¹ ∙ g b.
cancelˡ : (r : x ≡ y) (p : y ≡ z) → r ⁻¹ ∙ (r ∙ p) ≡ p
cancelˡ r p = J (λ _ p → r ⁻¹ ∙ (r ∙ p) ≡ p) (∙-invˡ r) p

prop→set : isProp A → isSet A
prop→set {A = A} f a b p q = through p ∙ through q ⁻¹
  where
  g : (y : A) → a ≡ y
  g y = f a y
  through : (p : a ≡ b) → p ≡ g a ⁻¹ ∙ g b
  through p = cancelˡ (g a) p ⁻¹ ∙ ap (λ r → g a ⁻¹ ∙ r) (apd g p)

-- Closure under Σ: a pair of propositions is a proposition.
prop-Σ : {P : A → Set ℓ′} → isProp A → ((a : A) → isProp (P a)) → isProp (Σ A P)
prop-Σ {P = P} pA pP (a , b) (a′ , b′) = pair-≡ (pA a a′) (pP a′ _ b′)

-- Being contractible is a proposition's strongest form: every contractible
-- type is equivalent to the unit type.
contr≃⊤ : isContr A → A ≃ ⊤
contr≃⊤ (c , h) = (λ _ → tt) , qinv→isEquiv (quasi (λ _ → c) (λ _ → refl) h)

------------------------------------------------------------------------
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
