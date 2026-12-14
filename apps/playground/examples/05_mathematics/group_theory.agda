module group_theory where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality and equational reasoning

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
        x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

------------------------------------------------------------------------
-- Groups

-- A group: a monoid in which every element has a two-sided inverse.
record Group (G : Set) : Set where
  infixl 7 _∙_
  infix  8 _⁻¹
  field
    _∙_       : G → G → G
    e         : G
    _⁻¹       : G → G
    assoc     : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
    identityˡ : ∀ x → e ∙ x ≡ x
    identityʳ : ∀ x → x ∙ e ≡ x
    inverseˡ  : ∀ x → x ⁻¹ ∙ x ≡ e
    inverseʳ  : ∀ x → x ∙ x ⁻¹ ≡ e

------------------------------------------------------------------------
-- Theorems that hold in every group

module Laws {G : Set} (𝔾 : Group G) where
  open Group 𝔾 using (_∙_; e; _⁻¹; assoc; identityˡ; identityʳ; inverseˡ; inverseʳ)

  -- Equations a ∙ x = b and x ∙ a = b have exactly one solution.
  solveˡ : ∀ a x b → a ∙ x ≡ b → x ≡ a ⁻¹ ∙ b
  solveˡ a x b p =
    x                ≡⟨ sym (identityˡ x) ⟩
    e ∙ x            ≡⟨ cong (_∙ x) (sym (inverseˡ a)) ⟩
    (a ⁻¹ ∙ a) ∙ x   ≡⟨ assoc (a ⁻¹) a x ⟩
    a ⁻¹ ∙ (a ∙ x)   ≡⟨ cong (a ⁻¹ ∙_) p ⟩
    a ⁻¹ ∙ b         ∎

  solveʳ : ∀ a x b → x ∙ a ≡ b → x ≡ b ∙ a ⁻¹
  solveʳ a x b p =
    x                ≡⟨ sym (identityʳ x) ⟩
    x ∙ e            ≡⟨ cong (x ∙_) (sym (inverseʳ a)) ⟩
    x ∙ (a ∙ a ⁻¹)   ≡⟨ sym (assoc x a (a ⁻¹)) ⟩
    (x ∙ a) ∙ a ⁻¹   ≡⟨ cong (_∙ a ⁻¹) p ⟩
    b ∙ a ⁻¹         ∎

  cancelˡ : ∀ a x y → a ∙ x ≡ a ∙ y → x ≡ y
  cancelˡ a x y p = trans (solveˡ a x (a ∙ y) p) (sym (solveˡ a y (a ∙ y) refl))

  cancelʳ : ∀ a x y → x ∙ a ≡ y ∙ a → x ≡ y
  cancelʳ a x y p = trans (solveʳ a x (y ∙ a) p) (sym (solveʳ a y (y ∙ a) refl))

  -- The identity and the inverses are unique.
  identity-unique : ∀ u → (∀ x → u ∙ x ≡ x) → u ≡ e
  identity-unique u left = trans (sym (identityʳ u)) (left e)

  inverse-unique : ∀ x y → y ∙ x ≡ e → y ≡ x ⁻¹
  inverse-unique x y p = trans (solveʳ x y e p) (identityˡ (x ⁻¹))

  ⁻¹-involutive : ∀ x → (x ⁻¹) ⁻¹ ≡ x
  ⁻¹-involutive x = sym (inverse-unique (x ⁻¹) x (inverseʳ x))

  e⁻¹ : e ⁻¹ ≡ e
  e⁻¹ = sym (inverse-unique e e (identityˡ e))

  -- Inverting a product reverses its factors.
  ⁻¹-anti : ∀ x y → (x ∙ y) ⁻¹ ≡ y ⁻¹ ∙ x ⁻¹
  ⁻¹-anti x y = sym (inverse-unique (x ∙ y) (y ⁻¹ ∙ x ⁻¹)
    ((y ⁻¹ ∙ x ⁻¹) ∙ (x ∙ y)    ≡⟨ assoc (y ⁻¹) (x ⁻¹) (x ∙ y) ⟩
     y ⁻¹ ∙ (x ⁻¹ ∙ (x ∙ y))    ≡⟨ cong (y ⁻¹ ∙_) (sym (assoc (x ⁻¹) x y)) ⟩
     y ⁻¹ ∙ ((x ⁻¹ ∙ x) ∙ y)    ≡⟨ cong (λ t → y ⁻¹ ∙ (t ∙ y)) (inverseˡ x) ⟩
     y ⁻¹ ∙ (e ∙ y)             ≡⟨ cong (y ⁻¹ ∙_) (identityˡ y) ⟩
     y ⁻¹ ∙ y                   ≡⟨ inverseˡ y ⟩
     e                          ∎))

  -- x ∙ y⁻¹ is the identity exactly when x and y are equal.
  ∙⁻¹-e : ∀ x y → x ∙ y ⁻¹ ≡ e → x ≡ y
  ∙⁻¹-e x y p = trans (inverse-unique (y ⁻¹) x p) (⁻¹-involutive y)

------------------------------------------------------------------------
-- Subgroups

-- A subgroup is a predicate that holds of the identity and is closed under
-- products and inverses.
record Subgroup {G : Set} (𝔾 : Group G) : Set₁ where
  open Group 𝔾 using (_∙_; e; _⁻¹)
  field
    member  : G → Set
    has-e   : member e
    has-∙   : ∀ {x y} → member x → member y → member (x ∙ y)
    has-⁻¹  : ∀ {x} → member x → member (x ⁻¹)

module Subgroups {G : Set} (𝔾 : Group G) where
  open Group 𝔾 using (_∙_; e; _⁻¹; assoc; identityˡ; identityʳ; inverseˡ; inverseʳ)
  open Laws 𝔾 using (e⁻¹; ⁻¹-anti; ⁻¹-involutive)

  -- The trivial subgroup and the whole group.
  trivial : Subgroup 𝔾
  trivial = record
    { member = λ x → x ≡ e
    ; has-e  = refl
    ; has-∙  = λ { refl refl → identityˡ e }
    ; has-⁻¹ = λ { refl → e⁻¹ } }

  whole : Subgroup 𝔾
  whole = record { member = λ _ → G ; has-e = e ; has-∙ = λ _ _ → e ; has-⁻¹ = λ _ → e }

  -- Two subgroups intersect in a subgroup.
  record _∧_ (A B : Set) : Set where
    constructor _,ᵖ_
    field
      left  : A
      right : B

  _∩_ : Subgroup 𝔾 → Subgroup 𝔾 → Subgroup 𝔾
  H ∩ K = record
    { member = λ x → Subgroup.member H x ∧ Subgroup.member K x
    ; has-e  = Subgroup.has-e H ,ᵖ Subgroup.has-e K
    ; has-∙  = λ p q → Subgroup.has-∙ H (_∧_.left p) (_∧_.left q)
                    ,ᵖ Subgroup.has-∙ K (_∧_.right p) (_∧_.right q)
    ; has-⁻¹ = λ p → Subgroup.has-⁻¹ H (_∧_.left p) ,ᵖ Subgroup.has-⁻¹ K (_∧_.right p) }

  -- The two ingredients of Lagrange's theorem. Membership of x⁻¹ ∙ y in H
  -- is an equivalence relation, whose classes are the left cosets xH ...
  module Cosets (H : Subgroup 𝔾) where
    open Subgroup H using (member; has-e; has-∙; has-⁻¹)

    _~_ : G → G → Set
    x ~ y = member (x ⁻¹ ∙ y)

    ~-refl : ∀ x → x ~ x
    ~-refl x rewrite inverseˡ x = has-e

    ~-sym : ∀ {x y} → x ~ y → y ~ x
    ~-sym {x} {y} p with has-⁻¹ p
    ... | q rewrite ⁻¹-anti (x ⁻¹) y | ⁻¹-involutive x = q

    ~-trans : ∀ {x y z} → x ~ y → y ~ z → x ~ z
    ~-trans {x} {y} {z} p q with has-∙ p q
    ... | r rewrite assoc (x ⁻¹) y (y ⁻¹ ∙ z) | sym (assoc y (y ⁻¹) z)
                  | inverseʳ y | identityˡ z = r

    -- ... and every coset is in bijection with H itself: multiplying by g
    -- on the left is undone by multiplying with g⁻¹. Counting these
    -- bijections for a finite group gives |G| = [G : H] · |H|; the counting
    -- is not formalised here.
    to : G → Σ G member → G
    to g (h , _) = g ∙ h

    to-coset : ∀ g (h : Σ G member) → g ~ to g h
    to-coset g (h , p) rewrite sym (assoc (g ⁻¹) g h) | inverseˡ g | identityˡ h = p

    from : ∀ g y → g ~ y → Σ G member
    from g y p = (g ⁻¹ ∙ y) , p

    to-from : ∀ g y (p : g ~ y) → to g (from g y p) ≡ y
    to-from g y p =
      trans (sym (assoc g (g ⁻¹) y)) (trans (cong (_∙ y) (inverseʳ g)) (identityˡ y))

    from-to : ∀ g (h : Σ G member) → fst (from g (to g h) (to-coset g h)) ≡ fst h
    from-to g (h , p) =
      trans (sym (assoc (g ⁻¹) g h)) (trans (cong (_∙ h) (inverseˡ g)) (identityˡ h))

------------------------------------------------------------------------
-- Homomorphisms

record Hom {G H : Set} (𝔾 : Group G) (ℍ : Group H) : Set where
  field
    map   : G → H
    map-∙ : ∀ x y → map (Group._∙_ 𝔾 x y) ≡ Group._∙_ ℍ (map x) (map y)

module Homomorphisms {G H : Set} {𝔾 : Group G} {ℍ : Group H} (f : Hom 𝔾 ℍ) where
  open Group 𝔾 using () renaming (_∙_ to _∙₁_; e to e₁; _⁻¹ to _⁻¹₁; identityˡ to identityˡ₁;
                                   inverseʳ to inverseʳ₁)
  open Group ℍ using (_∙_; e; _⁻¹; identityʳ; inverseʳ)
  open Hom f using (map; map-∙)
  open Laws ℍ using (cancelˡ; inverse-unique; ∙⁻¹-e)
  open Laws 𝔾 using () renaming (∙⁻¹-e to ∙⁻¹-e₁)

  -- A homomorphism preserves the identity and the inverses; neither needs
  -- to be required.
  map-e : map e₁ ≡ e
  map-e = cancelˡ (map e₁) (map e₁) e
    (trans (sym (map-∙ e₁ e₁)) (trans (cong map (identityˡ₁ e₁)) (sym (identityʳ (map e₁)))))

  map-⁻¹ : ∀ x → map (x ⁻¹₁) ≡ (map x) ⁻¹
  map-⁻¹ x = inverse-unique (map x) (map (x ⁻¹₁))
    (trans (sym (map-∙ (x ⁻¹₁) x))
           (trans (cong map (Group.inverseˡ 𝔾 x)) map-e))

  -- The kernel is a subgroup.
  kernel : Subgroup 𝔾
  kernel = record
    { member = λ x → map x ≡ e
    ; has-e  = map-e
    ; has-∙  = λ {x} {y} p q →
        trans (map-∙ x y) (trans (cong₂ _∙_ p q) (Group.identityˡ ℍ e))
    ; has-⁻¹ = λ {x} p →
        trans (map-⁻¹ x) (trans (cong _⁻¹ p) (Laws.e⁻¹ ℍ)) }

  -- A homomorphism is injective exactly when its kernel is trivial.
  Injective : Set
  Injective = ∀ x y → map x ≡ map y → x ≡ y

  trivial-kernel⇒injective : (∀ x → map x ≡ e → x ≡ e₁) → Injective
  trivial-kernel⇒injective trivial x y p = ∙⁻¹-e₁ x y (trivial (x ∙₁ (y ⁻¹₁))
    (trans (map-∙ x (y ⁻¹₁))
      (trans (cong₂ _∙_ p (map-⁻¹ y)) (inverseʳ (map y)))))

  injective⇒trivial-kernel : Injective → ∀ x → map x ≡ e → x ≡ e₁
  injective⇒trivial-kernel inj x p = inj x e₁ (trans p (sym map-e))

------------------------------------------------------------------------
-- Example: the cyclic group ℤ/4ℤ

data ℤ₄ : Set where
  0̂ 1̂ 2̂ 3̂ : ℤ₄

-- Rotation by one step generates the group.
rot : ℤ₄ → ℤ₄
rot 0̂ = 1̂
rot 1̂ = 2̂
rot 2̂ = 3̂
rot 3̂ = 0̂

rot⁴ : ∀ x → rot (rot (rot (rot x))) ≡ x
rot⁴ 0̂ = refl
rot⁴ 1̂ = refl
rot⁴ 2̂ = refl
rot⁴ 3̂ = refl

infixl 6 _⊕_

_⊕_ : ℤ₄ → ℤ₄ → ℤ₄
0̂ ⊕ y = y
1̂ ⊕ y = rot y
2̂ ⊕ y = rot (rot y)
3̂ ⊕ y = rot (rot (rot y))

-- Rotating the left summand rotates the sum.
rot-⊕ : ∀ x y → rot x ⊕ y ≡ rot (x ⊕ y)
rot-⊕ 0̂ y = refl
rot-⊕ 1̂ y = refl
rot-⊕ 2̂ y = refl
rot-⊕ 3̂ y = sym (rot⁴ y)

⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
⊕-assoc 0̂ y z = refl
⊕-assoc 1̂ y z = rot-⊕ y z
⊕-assoc 2̂ y z = trans (rot-⊕ (rot y) z) (cong rot (rot-⊕ y z))
⊕-assoc 3̂ y z =
  trans (rot-⊕ (rot (rot y)) z) (cong rot (trans (rot-⊕ (rot y) z) (cong rot (rot-⊕ y z))))

⊕-identityʳ : ∀ x → x ⊕ 0̂ ≡ x
⊕-identityʳ 0̂ = refl
⊕-identityʳ 1̂ = refl
⊕-identityʳ 2̂ = refl
⊕-identityʳ 3̂ = refl

⊖_ : ℤ₄ → ℤ₄
⊖ 0̂ = 0̂
⊖ 1̂ = 3̂
⊖ 2̂ = 2̂
⊖ 3̂ = 1̂

⊖-inverseˡ : ∀ x → (⊖ x) ⊕ x ≡ 0̂
⊖-inverseˡ 0̂ = refl
⊖-inverseˡ 1̂ = refl
⊖-inverseˡ 2̂ = refl
⊖-inverseˡ 3̂ = refl

⊖-inverseʳ : ∀ x → x ⊕ (⊖ x) ≡ 0̂
⊖-inverseʳ 0̂ = refl
⊖-inverseʳ 1̂ = refl
⊖-inverseʳ 2̂ = refl
⊖-inverseʳ 3̂ = refl

ℤ/4 : Group ℤ₄
ℤ/4 = record
  { _∙_ = _⊕_ ; e = 0̂ ; _⁻¹ = ⊖_ ; assoc = ⊕-assoc
  ; identityˡ = λ _ → refl ; identityʳ = ⊕-identityʳ
  ; inverseˡ = ⊖-inverseˡ ; inverseʳ = ⊖-inverseʳ }

-- The order of an element: the least n > 0 with n · x = 0.
times : Nat → ℤ₄ → ℤ₄
times zero    x = 0̂
times (suc n) x = x ⊕ times n x

order-1 : times 4 1̂ ≡ 0̂
order-1 = refl

order-2 : times 2 2̂ ≡ 0̂
order-2 = refl

------------------------------------------------------------------------
-- Example: reduction modulo 2 and its kernel {0, 2}

not : Bool → Bool
not true  = false
not false = true

_xor_ : Bool → Bool → Bool
false xor b = b
true  xor b = not b

not-not : ∀ b → not (not b) ≡ b
not-not true  = refl
not-not false = refl

xor-assoc : ∀ a b c → (a xor b) xor c ≡ a xor (b xor c)
xor-assoc false b c = refl
xor-assoc true false c = refl
xor-assoc true true  c = sym (not-not c)

xor-identityʳ : ∀ a → a xor false ≡ a
xor-identityʳ false = refl
xor-identityʳ true  = refl

xor-self : ∀ a → a xor a ≡ false
xor-self false = refl
xor-self true  = refl

-- ℤ/2ℤ: the Booleans under exclusive or, each element its own inverse.
ℤ/2 : Group Bool
ℤ/2 = record
  { _∙_ = _xor_ ; e = false ; _⁻¹ = λ b → b ; assoc = xor-assoc
  ; identityˡ = λ _ → refl ; identityʳ = xor-identityʳ
  ; inverseˡ = xor-self ; inverseʳ = xor-self }

odd : ℤ₄ → Bool
odd 0̂ = false
odd 1̂ = true
odd 2̂ = false
odd 3̂ = true

odd-rot : ∀ x → odd (rot x) ≡ not (odd x)
odd-rot 0̂ = refl
odd-rot 1̂ = refl
odd-rot 2̂ = refl
odd-rot 3̂ = refl

mod2 : Hom ℤ/4 ℤ/2
mod2 = record { map = odd ; map-∙ = map-∙ }
  where
    map-∙ : ∀ x y → odd (x ⊕ y) ≡ odd x xor odd y
    map-∙ 0̂ y = refl
    map-∙ 1̂ y = odd-rot y
    map-∙ 2̂ y = trans (odd-rot (rot y)) (trans (cong not (odd-rot y)) (not-not (odd y)))
    map-∙ 3̂ y = trans (odd-rot (rot (rot y)))
                  (cong not (trans (odd-rot (rot y)) (trans (cong not (odd-rot y)) (not-not (odd y)))))

-- The general theorems now apply: the kernel {0, 2} is a subgroup, and
-- reduction modulo 2 is not injective, since 2 is in the kernel.
open Homomorphisms mod2 using (kernel; injective⇒trivial-kernel; Injective)

two-in-kernel : Subgroup.member kernel 2̂
two-in-kernel = refl

data ⊥ : Set where

mod2-not-injective : Injective → ⊥
mod2-not-injective inj with injective⇒trivial-kernel inj 2̂ refl
... | ()
