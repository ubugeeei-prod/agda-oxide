module algebra where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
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
-- Structures

-- A monoid: an associative operation with a two-sided identity.
record Monoid (A : Set) : Set where
  infixl 7 _∙_
  field
    _∙_       : A → A → A
    ε         : A
    assoc     : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
    identityˡ : ∀ x → ε ∙ x ≡ x
    identityʳ : ∀ x → x ∙ ε ≡ x

-- A commutative monoid also lets its arguments swap.
record CommutativeMonoid (A : Set) : Set where
  field
    monoid : Monoid A
    comm   : ∀ x y → Monoid._∙_ monoid x y ≡ Monoid._∙_ monoid y x

-- A semiring: a commutative monoid (+, 0) and a monoid (*, 1), where
-- multiplication distributes over addition and 0 annihilates.
record Semiring (A : Set) : Set where
  field
    +-monoid : CommutativeMonoid A
    *-monoid : Monoid A
  _⊕_ = Monoid._∙_ (CommutativeMonoid.monoid +-monoid)
  _⊗_ = Monoid._∙_ *-monoid
  𝟘   = Monoid.ε (CommutativeMonoid.monoid +-monoid)
  field
    distribˡ : ∀ x y z → x ⊗ (y ⊕ z) ≡ (x ⊗ y) ⊕ (x ⊗ z)
    distribʳ : ∀ x y z → (y ⊕ z) ⊗ x ≡ (y ⊗ x) ⊕ (z ⊗ x)
    zeroˡ    : ∀ x → 𝟘 ⊗ x ≡ 𝟘
    zeroʳ    : ∀ x → x ⊗ 𝟘 ≡ 𝟘

-- A ring: addition also has inverses. Annihilation by 0 is not an axiom
-- here; it is derived below.
record Ring (A : Set) : Set where
  infixl 6 _+ᴿ_
  infixl 7 _*ᴿ_
  field
    _+ᴿ_ _*ᴿ_ : A → A → A
    -ᴿ_       : A → A
    0ᴿ 1ᴿ     : A
    +-assoc   : ∀ x y z → (x +ᴿ y) +ᴿ z ≡ x +ᴿ (y +ᴿ z)
    +-comm    : ∀ x y → x +ᴿ y ≡ y +ᴿ x
    +-identity : ∀ x → 0ᴿ +ᴿ x ≡ x
    -‿inverse : ∀ x → (-ᴿ x) +ᴿ x ≡ 0ᴿ
    *-assoc   : ∀ x y z → (x *ᴿ y) *ᴿ z ≡ x *ᴿ (y *ᴿ z)
    *-identityˡ : ∀ x → 1ᴿ *ᴿ x ≡ x
    *-identityʳ : ∀ x → x *ᴿ 1ᴿ ≡ x
    distribˡ  : ∀ x y z → x *ᴿ (y +ᴿ z) ≡ (x *ᴿ y) +ᴿ (x *ᴿ z)
    distribʳ  : ∀ x y z → (y +ᴿ z) *ᴿ x ≡ (y *ᴿ x) +ᴿ (z *ᴿ x)

------------------------------------------------------------------------
-- Laws that hold in every monoid

module MonoidLaws {A : Set} (M : Monoid A) where
  open Monoid M using (_∙_; ε; assoc; identityˡ; identityʳ)

  -- The identity is unique: any left identity equals ε.
  identity-unique : ∀ e → (∀ x → e ∙ x ≡ x) → e ≡ ε
  identity-unique e left = trans (sym (identityʳ e)) (left ε)

  -- Powers xⁿ = x ∙ … ∙ x.
  pow : Nat → A → A
  pow zero    x = ε
  pow (suc n) x = x ∙ pow n x

  pow-+ : ∀ m n x → pow (m + n) x ≡ pow m x ∙ pow n x
  pow-+ zero    n x = sym (identityˡ (pow n x))
  pow-+ (suc m) n x =
    x ∙ pow (m + n) x          ≡⟨ cong (x ∙_) (pow-+ m n x) ⟩
    x ∙ (pow m x ∙ pow n x)    ≡⟨ sym (assoc x (pow m x) (pow n x)) ⟩
    (x ∙ pow m x) ∙ pow n x    ∎

  pow-* : ∀ m n x → pow (m * n) x ≡ pow m (pow n x)
  pow-* zero    n x = refl
  pow-* (suc m) n x =
    pow (n + m * n) x            ≡⟨ pow-+ n (m * n) x ⟩
    pow n x ∙ pow (m * n) x      ≡⟨ cong (pow n x ∙_) (pow-* m n x) ⟩
    pow n x ∙ pow m (pow n x)    ∎

-- In a commutative monoid, the middle terms of a product can swap, and
-- powers distribute over products.
module CommutativeLaws {A : Set} (C : CommutativeMonoid A) where
  open CommutativeMonoid C using (monoid; comm)
  open Monoid monoid using (_∙_; ε; assoc; identityˡ)
  open MonoidLaws monoid using (pow)

  interchange : ∀ a b c d → (a ∙ b) ∙ (c ∙ d) ≡ (a ∙ c) ∙ (b ∙ d)
  interchange a b c d =
    (a ∙ b) ∙ (c ∙ d)  ≡⟨ assoc a b (c ∙ d) ⟩
    a ∙ (b ∙ (c ∙ d))  ≡⟨ cong (a ∙_) (sym (assoc b c d)) ⟩
    a ∙ ((b ∙ c) ∙ d)  ≡⟨ cong (λ t → a ∙ (t ∙ d)) (comm b c) ⟩
    a ∙ ((c ∙ b) ∙ d)  ≡⟨ cong (a ∙_) (assoc c b d) ⟩
    a ∙ (c ∙ (b ∙ d))  ≡⟨ sym (assoc a c (b ∙ d)) ⟩
    (a ∙ c) ∙ (b ∙ d)  ∎

  pow-∙ : ∀ n x y → pow n (x ∙ y) ≡ pow n x ∙ pow n y
  pow-∙ zero    x y = sym (identityˡ ε)
  pow-∙ (suc n) x y =
    (x ∙ y) ∙ pow n (x ∙ y)        ≡⟨ cong ((x ∙ y) ∙_) (pow-∙ n x y) ⟩
    (x ∙ y) ∙ (pow n x ∙ pow n y)  ≡⟨ interchange x y (pow n x) (pow n y) ⟩
    (x ∙ pow n x) ∙ (y ∙ pow n y)  ∎

------------------------------------------------------------------------
-- Laws that hold in every ring

module RingLaws {A : Set} (R : Ring A) where
  open Ring R using (_+ᴿ_; _*ᴿ_; -ᴿ_; 0ᴿ; +-assoc; +-comm; +-identity;
                     -‿inverse; distribˡ; distribʳ)

  +-identityʳ : ∀ x → x +ᴿ 0ᴿ ≡ x
  +-identityʳ x = trans (+-comm x 0ᴿ) (+-identity x)

  -- Adding the same element on the left can be cancelled.
  cancelˡ : ∀ a x y → a +ᴿ x ≡ a +ᴿ y → x ≡ y
  cancelˡ a x y p =
    x                      ≡⟨ sym (+-identity x) ⟩
    0ᴿ +ᴿ x                ≡⟨ cong (_+ᴿ x) (sym (-‿inverse a)) ⟩
    ((-ᴿ a) +ᴿ a) +ᴿ x     ≡⟨ +-assoc (-ᴿ a) a x ⟩
    (-ᴿ a) +ᴿ (a +ᴿ x)     ≡⟨ cong ((-ᴿ a) +ᴿ_) p ⟩
    (-ᴿ a) +ᴿ (a +ᴿ y)     ≡⟨ sym (+-assoc (-ᴿ a) a y) ⟩
    ((-ᴿ a) +ᴿ a) +ᴿ y     ≡⟨ cong (_+ᴿ y) (-‿inverse a) ⟩
    0ᴿ +ᴿ y                ≡⟨ +-identity y ⟩
    y                      ∎

  -- Zero annihilates, although no axiom says so.
  zeroʳ : ∀ x → x *ᴿ 0ᴿ ≡ 0ᴿ
  zeroʳ x = cancelˡ (x *ᴿ 0ᴿ) (x *ᴿ 0ᴿ) 0ᴿ
    ((x *ᴿ 0ᴿ) +ᴿ (x *ᴿ 0ᴿ)  ≡⟨ sym (distribˡ x 0ᴿ 0ᴿ) ⟩
     x *ᴿ (0ᴿ +ᴿ 0ᴿ)         ≡⟨ cong (x *ᴿ_) (+-identity 0ᴿ) ⟩
     x *ᴿ 0ᴿ                 ≡⟨ sym (+-identityʳ (x *ᴿ 0ᴿ)) ⟩
     (x *ᴿ 0ᴿ) +ᴿ 0ᴿ         ∎)

  zeroˡ : ∀ x → 0ᴿ *ᴿ x ≡ 0ᴿ
  zeroˡ x = cancelˡ (0ᴿ *ᴿ x) (0ᴿ *ᴿ x) 0ᴿ
    ((0ᴿ *ᴿ x) +ᴿ (0ᴿ *ᴿ x)  ≡⟨ sym (distribʳ x 0ᴿ 0ᴿ) ⟩
     (0ᴿ +ᴿ 0ᴿ) *ᴿ x         ≡⟨ cong (_*ᴿ x) (+-identity 0ᴿ) ⟩
     0ᴿ *ᴿ x                 ≡⟨ sym (+-identityʳ (0ᴿ *ᴿ x)) ⟩
     (0ᴿ *ᴿ x) +ᴿ 0ᴿ         ∎)

  -- Inverses are unique, so negation is an involution.
  inverse-unique : ∀ x y → y +ᴿ x ≡ 0ᴿ → y ≡ -ᴿ x
  inverse-unique x y p = cancelˡ x y (-ᴿ x)
    (trans (+-comm x y) (trans p (sym (trans (+-comm x (-ᴿ x)) (-‿inverse x)))))

  -‿involutive : ∀ x → -ᴿ (-ᴿ x) ≡ x
  -‿involutive x = sym (inverse-unique (-ᴿ x) x
    (trans (+-comm x (-ᴿ x)) (-‿inverse x)))

  -- A negated factor can move out of a product.
  -‿*ˡ : ∀ x y → (-ᴿ x) *ᴿ y ≡ -ᴿ (x *ᴿ y)
  -‿*ˡ x y = inverse-unique (x *ᴿ y) ((-ᴿ x) *ᴿ y)
    (trans (sym (distribʳ y (-ᴿ x) x)) (trans (cong (_*ᴿ y) (-‿inverse x)) (zeroˡ y)))

------------------------------------------------------------------------
-- Homomorphisms

record Hom {A B : Set} (M : Monoid A) (N : Monoid B) : Set where
  field
    map  : A → B
    map-∙ : ∀ x y → map (Monoid._∙_ M x y) ≡ Monoid._∙_ N (map x) (map y)
    map-ε : map (Monoid.ε M) ≡ Monoid.ε N

-- Identities and composites of homomorphisms are homomorphisms.
idᴴ : ∀ {A} {M : Monoid A} → Hom M M
idᴴ = record { map = λ x → x ; map-∙ = λ _ _ → refl ; map-ε = refl }

_∘ᴴ_ : ∀ {A B C} {L : Monoid A} {M : Monoid B} {N : Monoid C} →
       Hom M N → Hom L M → Hom L N
g ∘ᴴ f = record
  { map  = λ x → Hom.map g (Hom.map f x)
  ; map-∙ = λ x y → trans (cong (Hom.map g) (Hom.map-∙ f x y))
                          (Hom.map-∙ g (Hom.map f x) (Hom.map f y))
  ; map-ε = trans (cong (Hom.map g) (Hom.map-ε f)) (Hom.map-ε g)
  }

------------------------------------------------------------------------
-- Lists: the free monoid

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

Free : (A : Set) → Monoid (List A)
Free A = record { _∙_ = _++_ ; ε = [] ; assoc = ++-assoc
                ; identityˡ = λ _ → refl ; identityʳ = ++-identityʳ }

-- The universal property: every map of generators extends to exactly one
-- homomorphism out of the free monoid.
module Universal {A B : Set} (M : Monoid B) (g : A → B) where
  open Monoid M using (_∙_; ε; assoc; identityˡ; identityʳ)

  fold : List A → B
  fold []       = ε
  fold (x ∷ xs) = g x ∙ fold xs

  fold-++ : ∀ xs ys → fold (xs ++ ys) ≡ fold xs ∙ fold ys
  fold-++ []       ys = sym (identityˡ (fold ys))
  fold-++ (x ∷ xs) ys =
    trans (cong (g x ∙_) (fold-++ xs ys)) (sym (assoc (g x) (fold xs) (fold ys)))

  extend : Hom (Free A) M
  extend = record { map = fold ; map-∙ = fold-++ ; map-ε = refl }

  -- Existence: the extension agrees with g on generators.
  extends : ∀ x → fold (x ∷ []) ≡ g x
  extends x = identityʳ (g x)

  -- Uniqueness: any homomorphism that agrees with g on generators is fold.
  unique : (h : Hom (Free A) M) → (∀ x → Hom.map h (x ∷ []) ≡ g x) →
           ∀ xs → Hom.map h xs ≡ fold xs
  unique h agrees []       = Hom.map-ε h
  unique h agrees (x ∷ xs) =
    Hom.map h ((x ∷ []) ++ xs)            ≡⟨ Hom.map-∙ h (x ∷ []) xs ⟩
    Hom.map h (x ∷ []) ∙ Hom.map h xs     ≡⟨ cong₂ _∙_ (agrees x) (unique h agrees xs) ⟩
    g x ∙ fold xs                         ∎

------------------------------------------------------------------------
-- Instances: the naturals

+-assocℕ : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assocℕ zero    n p = refl
+-assocℕ (suc m) n p = cong suc (+-assocℕ m n p)

+-identityʳℕ : ∀ n → n + zero ≡ n
+-identityʳℕ zero    = refl
+-identityʳℕ (suc n) = cong suc (+-identityʳℕ n)

+-sucℕ : ∀ m n → m + suc n ≡ suc (m + n)
+-sucℕ zero    n = refl
+-sucℕ (suc m) n = cong suc (+-sucℕ m n)

+-commℕ : ∀ m n → m + n ≡ n + m
+-commℕ zero    n = sym (+-identityʳℕ n)
+-commℕ (suc m) n = trans (cong suc (+-commℕ m n)) (sym (+-sucℕ n m))

*-distribʳℕ : ∀ x y z → (y + z) * x ≡ y * x + z * x
*-distribʳℕ x zero    z = refl
*-distribʳℕ x (suc y) z =
  trans (cong (x +_) (*-distribʳℕ x y z)) (sym (+-assocℕ x (y * x) (z * x)))

*-zeroʳℕ : ∀ n → n * zero ≡ zero
*-zeroʳℕ zero    = refl
*-zeroʳℕ (suc n) = *-zeroʳℕ n

*-identityʳℕ : ∀ n → n * 1 ≡ n
*-identityʳℕ zero    = refl
*-identityʳℕ (suc n) = cong suc (*-identityʳℕ n)

*-sucℕ : ∀ m n → m * suc n ≡ m + m * n
*-sucℕ zero    n = refl
*-sucℕ (suc m) n = cong suc
  (n + m * suc n      ≡⟨ cong (n +_) (*-sucℕ m n) ⟩
   n + (m + m * n)    ≡⟨ sym (+-assocℕ n m (m * n)) ⟩
   (n + m) + m * n    ≡⟨ cong (_+ m * n) (+-commℕ n m) ⟩
   (m + n) + m * n    ≡⟨ +-assocℕ m n (m * n) ⟩
   m + (n + m * n)    ∎)

*-commℕ : ∀ m n → m * n ≡ n * m
*-commℕ zero    n = sym (*-zeroʳℕ n)
*-commℕ (suc m) n = trans (cong (n +_) (*-commℕ m n)) (sym (*-sucℕ n m))

*-assocℕ : ∀ m n p → (m * n) * p ≡ m * (n * p)
*-assocℕ zero    n p = refl
*-assocℕ (suc m) n p =
  trans (*-distribʳℕ p n (m * n)) (cong (n * p +_) (*-assocℕ m n p))

ℕ+ : CommutativeMonoid Nat
ℕ+ = record
  { monoid = record { _∙_ = _+_ ; ε = 0 ; assoc = +-assocℕ
                    ; identityˡ = λ _ → refl ; identityʳ = +-identityʳℕ }
  ; comm = +-commℕ }

ℕ* : Monoid Nat
ℕ* = record { _∙_ = _*_ ; ε = 1 ; assoc = *-assocℕ
            ; identityˡ = +-identityʳℕ ; identityʳ = *-identityʳℕ }

ℕ-semiring : Semiring Nat
ℕ-semiring = record
  { +-monoid = ℕ+ ; *-monoid = ℕ*
  ; distribˡ = λ x y z → trans (*-commℕ x (y + z))
      (trans (*-distribʳℕ x y z) (cong₂ _+_ (*-commℕ y x) (*-commℕ z x)))
  ; distribʳ = *-distribʳℕ
  ; zeroˡ = λ _ → refl ; zeroʳ = *-zeroʳℕ }

-- Powers in (ℕ, *, 1) are exponentiation, and the laws come for free.
open MonoidLaws ℕ* using (pow; pow-+; pow-*)

_^_ : Nat → Nat → Nat
x ^ n = pow n x

-- x^(m+n) = x^m · x^n and x^(m·n) = (x^n)^m, as instances of the monoid laws.
^-+ : ∀ x m n → x ^ (m + n) ≡ x ^ m * x ^ n
^-+ x m n = pow-+ m n x

^-* : ∀ x m n → x ^ (m * n) ≡ (x ^ n) ^ m
^-* x m n = pow-* m n x

two-to-the-ten : 2 ^ 10 ≡ 1024
two-to-the-ten = refl

------------------------------------------------------------------------
-- Instances: the Booleans form a ring with exclusive or and conjunction

_xor_ : Bool → Bool → Bool
false xor b = b
true  xor false = true
true  xor true  = false

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false

xor-assoc : ∀ a b c → (a xor b) xor c ≡ a xor (b xor c)
xor-assoc false b     c     = refl
xor-assoc true  false c     = refl
xor-assoc true  true  false = refl
xor-assoc true  true  true  = refl

xor-comm : ∀ a b → a xor b ≡ b xor a
xor-comm false false = refl
xor-comm false true  = refl
xor-comm true  false = refl
xor-comm true  true  = refl

∧-assoc : ∀ a b c → (a ∧ b) ∧ c ≡ a ∧ (b ∧ c)
∧-assoc true  b c = refl
∧-assoc false b c = refl

∧-identityʳ : ∀ a → a ∧ true ≡ a
∧-identityʳ true  = refl
∧-identityʳ false = refl

∧-distribˡ : ∀ a b c → a ∧ (b xor c) ≡ (a ∧ b) xor (a ∧ c)
∧-distribˡ true  b c = refl
∧-distribˡ false b c = refl

∧-distribʳ : ∀ a b c → (b xor c) ∧ a ≡ (b ∧ a) xor (c ∧ a)
∧-distribʳ a     false c = refl
∧-distribʳ false true  false = refl
∧-distribʳ false true  true  = refl
∧-distribʳ true  true  false = refl
∧-distribʳ true  true  true  = refl

xor-self : ∀ a → a xor a ≡ false
xor-self false = refl
xor-self true  = refl

-- Every Boolean is its own additive inverse.
Bool-ring : Ring Bool
Bool-ring = record
  { _+ᴿ_ = _xor_ ; _*ᴿ_ = _∧_ ; -ᴿ_ = λ a → a ; 0ᴿ = false ; 1ᴿ = true
  ; +-assoc = xor-assoc ; +-comm = xor-comm ; +-identity = λ _ → refl
  ; -‿inverse = xor-self ; *-assoc = ∧-assoc
  ; *-identityˡ = λ _ → refl ; *-identityʳ = ∧-identityʳ
  ; distribˡ = ∧-distribˡ ; distribʳ = ∧-distribʳ }

-- The derived ring laws apply to the Booleans.
open RingLaws Bool-ring using () renaming (zeroʳ to ∧-false)

------------------------------------------------------------------------
-- Folding out of the free monoid

-- Length and sum are the homomorphisms that send each generator to 1 and
-- to itself.
open Universal (CommutativeMonoid.monoid ℕ+) (λ (_ : Nat) → 1)
  using () renaming (fold to length; fold-++ to length-++)
open Universal (CommutativeMonoid.monoid ℕ+) (λ (n : Nat) → n)
  using () renaming (fold to sum; unique to sum-unique)

length-example : length (1 ∷ 2 ∷ 3 ∷ []) ≡ 3
length-example = refl

sum-example : sum (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ 10
sum-example = refl
