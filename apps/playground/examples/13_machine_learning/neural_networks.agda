module neural_networks where

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Neural networks with layers typed by their dimensions: a layer from m
-- inputs to n outputs holds an n × m weight matrix, and a network only
-- type-checks when each layer's input size is the previous output size.
--
-- Proved, over every commutative semiring, for linear layers:
--   * the chain rule: the derivative of x ↦ W₂(W₁x) is the product W₂W₁,
--     exactly, since W₂(W₁(x + h)) = W₂(W₁x) + (W₂W₁)h;
--   * backpropagation: the backward pass δ ↦ δᵀW satisfies the adjoint
--     identity ⟨δ, Wx⟩ = ⟨δᵀW, x⟩, so it computes the gradient of ⟨δ, Wx⟩
--     with respect to x, and the backward pass of a composite is the
--     composite of the backward passes in reverse order;
--   * the gradient with respect to the weights is the outer product δxᵀ:
--     ⟨δ, Vx⟩ = ⟨δxᵀ, V⟩ for every direction V.
-- Proved by evaluation on every input: a two-layer ReLU network computes
-- exclusive or. Not covered: the derivative of ReLU, and training.

infixr 5 _∷_

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- An m × n matrix is m rows of length n.
Matrix : Set → Nat → Nat → Set
Matrix A m n = Vec (Vec A n) m

------------------------------------------------------------------------
-- Linear algebra, for any semiring operations

record Ops (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  field
    _+_ _*_ : A → A → A
    0#      : A

module Linear {A : Set} (O : Ops A) where
  open Ops O using (_+_; _*_; 0#)

  infixl 6 _⊕_
  infixr 7 _•_

  zeros : ∀ n → Vec A n
  zeros zero    = []
  zeros (suc n) = 0# ∷ zeros n

  _⊕_ : ∀ {n} → Vec A n → Vec A n → Vec A n
  []      ⊕ []      = []
  (a ∷ u) ⊕ (b ∷ v) = (a + b) ∷ (u ⊕ v)

  _•_ : ∀ {n} → A → Vec A n → Vec A n
  c • []      = []
  c • (a ∷ u) = (c * a) ∷ (c • u)

  dot : ∀ {n} → Vec A n → Vec A n → A
  dot []       []       = 0#
  dot (a ∷ u) (b ∷ v) = a * b + dot u v

  -- The forward pass of a linear layer: W x.
  mv : ∀ {m n} → Matrix A m n → Vec A n → Vec A m
  mv W x = map (λ row → dot row x) W

  -- The backward pass: δᵀ W, the sum of the rows of W weighted by δ.
  vm : ∀ {m n} → Vec A m → Matrix A m n → Vec A n
  vm {n = n} []      []      = zeros n
  vm         (a ∷ δ) (r ∷ W) = (a • r) ⊕ vm δ W

  -- The product W₂ W₁: each row of W₂ is sent through the backward pass of W₁.
  mm : ∀ {m n p} → Matrix A m n → Matrix A n p → Matrix A m p
  mm W₂ W₁ = map (λ row → vm row W₁) W₂

  outer : ∀ {m n} → Vec A m → Vec A n → Matrix A m n
  outer δ x = map (λ d → d • x) δ

  -- The Frobenius inner product of two matrices.
  frob : ∀ {m n} → Matrix A m n → Matrix A m n → A
  frob []      []      = 0#
  frob (a ∷ U) (b ∷ V) = dot a b + frob U V

record Laws {A : Set} (O : Ops A) : Set where
  open Ops O using (_+_; _*_; 0#)
  field
    +-assoc     : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm      : ∀ x y → x + y ≡ y + x
    +-identityʳ : ∀ x → x + 0# ≡ x
    *-assoc     : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm      : ∀ x y → x * y ≡ y * x
    distribʳ    : ∀ x y z → (x + y) * z ≡ x * z + y * z
    *-zeroˡ     : ∀ x → 0# * x ≡ 0#

------------------------------------------------------------------------
-- The theorems, for every commutative semiring

module Calculus {A : Set} (O : Ops A) (L : Laws O) where
  open Ops O using (_+_; _*_; 0#)
  open Laws L
    using (+-assoc; +-comm; +-identityʳ; *-assoc; *-comm; distribʳ; *-zeroˡ)
  open Linear O using (zeros; _⊕_; _•_; dot; mv; vm; mm; outer; frob)

  +-identityˡ : ∀ a → 0# + a ≡ a
  +-identityˡ a = trans (+-comm 0# a) (+-identityʳ a)

  distribˡ : ∀ a b c → a * (b + c) ≡ a * b + a * c
  distribˡ a b c =
    trans (*-comm a (b + c))
      (trans (distribʳ b c a) (cong₂ _+_ (*-comm b a) (*-comm c a)))

  *-zeroʳ : ∀ a → a * 0# ≡ 0#
  *-zeroʳ a = trans (*-comm a 0#) (*-zeroˡ a)

  interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (a +_) (sym (+-assoc b c d)))
        (trans (cong (λ t → a + (t + d)) (+-comm b c))
          (trans (cong (a +_) (+-assoc c b d)) (sym (+-assoc a c (b + d))))))

  -- Vector lemmas, each by the scalar law in every coordinate.
  ⊕-identityˡ : ∀ {n} (v : Vec A n) → zeros n ⊕ v ≡ v
  ⊕-identityˡ []      = refl
  ⊕-identityˡ (b ∷ v) = cong₂ _∷_ (+-identityˡ b) (⊕-identityˡ v)

  ⊕-interchange : ∀ {n} (a b c d : Vec A n) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  ⊕-interchange []      []      []      []      = refl
  ⊕-interchange (a ∷ u) (b ∷ v) (c ∷ w) (d ∷ x) =
    cong₂ _∷_ (interchange a b c d) (⊕-interchange u v w x)

  •-zeros : ∀ {n} c → c • zeros n ≡ zeros n
  •-zeros {zero}  c = refl
  •-zeros {suc n} c = cong₂ _∷_ (*-zeroʳ c) (•-zeros c)

  zero-• : ∀ {n} (v : Vec A n) → 0# • v ≡ zeros n
  zero-• []      = refl
  zero-• (a ∷ v) = cong₂ _∷_ (*-zeroˡ a) (zero-• v)

  •-assoc : ∀ {n} c a (v : Vec A n) → c • (a • v) ≡ (c * a) • v
  •-assoc c a []      = refl
  •-assoc c a (b ∷ v) = cong₂ _∷_ (sym (*-assoc c a b)) (•-assoc c a v)

  •-distribʳ : ∀ {n} a b (v : Vec A n) → (a + b) • v ≡ (a • v) ⊕ (b • v)
  •-distribʳ a b []      = refl
  •-distribʳ a b (c ∷ v) = cong₂ _∷_ (distribʳ a b c) (•-distribʳ a b v)

  •-distribˡ : ∀ {n} c (u v : Vec A n) → c • (u ⊕ v) ≡ (c • u) ⊕ (c • v)
  •-distribˡ c []      []      = refl
  •-distribˡ c (a ∷ u) (b ∷ v) = cong₂ _∷_ (distribˡ c a b) (•-distribˡ c u v)

  -- The inner product is bilinear and symmetric.
  dot-zeros : ∀ {n} (x : Vec A n) → dot (zeros n) x ≡ 0#
  dot-zeros []      = refl
  dot-zeros (b ∷ x) = trans (cong₂ _+_ (*-zeroˡ b) (dot-zeros x)) (+-identityʳ 0#)

  dot-⊕ : ∀ {n} (u v x : Vec A n) → dot (u ⊕ v) x ≡ dot u x + dot v x
  dot-⊕ []      []      []      = sym (+-identityʳ 0#)
  dot-⊕ (a ∷ u) (b ∷ v) (c ∷ x) =
    trans (cong₂ _+_ (distribʳ a b c) (dot-⊕ u v x))
          (interchange (a * c) (b * c) (dot u x) (dot v x))

  dot-• : ∀ {n} k (u x : Vec A n) → dot (k • u) x ≡ k * dot u x
  dot-• k []      []      = sym (*-zeroʳ k)
  dot-• k (a ∷ u) (c ∷ x) =
    trans (cong₂ _+_ (*-assoc k a c) (dot-• k u x)) (sym (distribˡ k (a * c) (dot u x)))

  dot-comm : ∀ {n} (u v : Vec A n) → dot u v ≡ dot v u
  dot-comm []      []      = refl
  dot-comm (a ∷ u) (b ∷ v) = cong₂ _+_ (*-comm a b) (dot-comm u v)

  dot-⊕ʳ : ∀ {n} (x u v : Vec A n) → dot x (u ⊕ v) ≡ dot x u + dot x v
  dot-⊕ʳ x u v =
    trans (dot-comm x (u ⊕ v))
      (trans (dot-⊕ u v x) (cong₂ _+_ (dot-comm u x) (dot-comm v x)))

  -- The adjoint identity ⟨δ, W x⟩ = ⟨δᵀ W, x⟩.
  adjoint : ∀ {m n} (δ : Vec A m) (W : Matrix A m n) x → dot δ (mv W x) ≡ dot (vm δ W) x
  adjoint []      []      x = sym (dot-zeros x)
  adjoint (a ∷ δ) (r ∷ W) x =
    trans (cong (a * dot r x +_) (adjoint δ W x))
      (sym (trans (dot-⊕ (a • r) (vm δ W) x) (cong (_+ dot (vm δ W) x) (dot-• a r x))))

  -- A linear layer is its own derivative: W(x + h) = Wx + Wh.
  mv-⊕ : ∀ {m n} (W : Matrix A m n) x h → mv W (x ⊕ h) ≡ mv W x ⊕ mv W h
  mv-⊕ []      x h = refl
  mv-⊕ (r ∷ W) x h = cong₂ _∷_ (dot-⊕ʳ r x h) (mv-⊕ W x h)

  -- The product matrix computes the composite.
  mv-mm : ∀ {m n p} (W₂ : Matrix A m n) (W₁ : Matrix A n p) x →
    mv (mm W₂ W₁) x ≡ mv W₂ (mv W₁ x)
  mv-mm []        W₁ x = refl
  mv-mm (r ∷ W₂) W₁ x = cong₂ _∷_ (sym (adjoint r W₁ x)) (mv-mm W₂ W₁ x)

  -- The chain rule for two linear layers.
  chain-rule : ∀ {m n p} (W₂ : Matrix A m n) (W₁ : Matrix A n p) x h →
    mv W₂ (mv W₁ (x ⊕ h)) ≡ mv W₂ (mv W₁ x) ⊕ mv (mm W₂ W₁) h
  chain-rule W₂ W₁ x h =
    trans (cong (mv W₂) (mv-⊕ W₁ x h))
      (trans (mv-⊕ W₂ (mv W₁ x) (mv W₁ h)) (cong (mv W₂ (mv W₁ x) ⊕_) (sym (mv-mm W₂ W₁ h))))

  -- The backward pass is linear in the incoming gradient.
  vm-zeros : ∀ {m n} (W : Matrix A m n) → vm (zeros m) W ≡ zeros n
  vm-zeros []      = refl
  vm-zeros (r ∷ W) = trans (cong₂ _⊕_ (zero-• r) (vm-zeros W)) (⊕-identityˡ (zeros _))

  vm-⊕ : ∀ {m n} (u v : Vec A m) (W : Matrix A m n) → vm (u ⊕ v) W ≡ vm u W ⊕ vm v W
  vm-⊕ {n = n} []      []      [] = sym (⊕-identityˡ (zeros n))
  vm-⊕ (a ∷ u) (b ∷ v) (r ∷ W) =
    trans (cong₂ _⊕_ (•-distribʳ a b r) (vm-⊕ u v W))
          (⊕-interchange (a • r) (b • r) (vm u W) (vm v W))

  vm-• : ∀ {m n} c (u : Vec A m) (W : Matrix A m n) → vm (c • u) W ≡ c • vm u W
  vm-• c []      [] = sym (•-zeros c)
  vm-• c (a ∷ u) (r ∷ W) =
    trans (cong₂ _⊕_ (sym (•-assoc c a r)) (vm-• c u W))
          (sym (•-distribˡ c (a • r) (vm u W)))

  -- Backpropagation through the composite is backpropagation through
  -- W₂ and then through W₁.
  backprop : ∀ {m n p} (δ : Vec A m) (W₂ : Matrix A m n) (W₁ : Matrix A n p) →
    vm δ (mm W₂ W₁) ≡ vm (vm δ W₂) W₁
  backprop []      []        W₁ = sym (vm-zeros W₁)
  backprop (a ∷ δ) (r ∷ W₂) W₁ =
    trans (cong₂ _⊕_ (sym (vm-• a r W₁)) (backprop δ W₂ W₁))
          (sym (vm-⊕ (a • r) (vm δ W₂) W₁))

  -- The gradient of ⟨δ, W x⟩ with respect to W is the outer product δ xᵀ.
  weight-gradient : ∀ {m n} (δ : Vec A m) (V : Matrix A m n) x →
    dot δ (mv V x) ≡ frob (outer δ x) V
  weight-gradient []      []      x = refl
  weight-gradient (d ∷ δ) (v ∷ V) x =
    cong₂ _+_ (trans (cong (d *_) (dot-comm v x)) (sym (dot-• d x v)))
              (weight-gradient δ V x)

------------------------------------------------------------------------
-- The naturals are a commutative semiring, so the theorems apply to them.

+-assocℕ : ∀ x y z → (x +ℕ y) +ℕ z ≡ x +ℕ (y +ℕ z)
+-assocℕ zero    y z = refl
+-assocℕ (suc x) y z = cong suc (+-assocℕ x y z)

+-identityʳℕ : ∀ x → x +ℕ 0 ≡ x
+-identityʳℕ zero    = refl
+-identityʳℕ (suc x) = cong suc (+-identityʳℕ x)

+-sucℕ : ∀ x y → x +ℕ suc y ≡ suc (x +ℕ y)
+-sucℕ zero    y = refl
+-sucℕ (suc x) y = cong suc (+-sucℕ x y)

+-commℕ : ∀ x y → x +ℕ y ≡ y +ℕ x
+-commℕ zero    y = sym (+-identityʳℕ y)
+-commℕ (suc x) y = trans (cong suc (+-commℕ x y)) (sym (+-sucℕ y x))

distribʳℕ : ∀ x y z → (x +ℕ y) *ℕ z ≡ x *ℕ z +ℕ y *ℕ z
distribʳℕ zero    y z = refl
distribʳℕ (suc x) y z = trans (cong (z +ℕ_) (distribʳℕ x y z)) (sym (+-assocℕ z (x *ℕ z) (y *ℕ z)))

*-assocℕ : ∀ x y z → (x *ℕ y) *ℕ z ≡ x *ℕ (y *ℕ z)
*-assocℕ zero    y z = refl
*-assocℕ (suc x) y z = trans (distribʳℕ y (x *ℕ y) z) (cong (y *ℕ z +ℕ_) (*-assocℕ x y z))

*-zeroʳℕ : ∀ x → x *ℕ 0 ≡ 0
*-zeroʳℕ zero    = refl
*-zeroʳℕ (suc x) = *-zeroʳℕ x

*-sucℕ : ∀ x y → x *ℕ suc y ≡ x +ℕ x *ℕ y
*-sucℕ zero    y = refl
*-sucℕ (suc x) y =
  cong suc (trans (cong (y +ℕ_) (*-sucℕ x y))
    (trans (sym (+-assocℕ y x (x *ℕ y)))
      (trans (cong (_+ℕ x *ℕ y) (+-commℕ y x)) (+-assocℕ x y (x *ℕ y)))))

*-commℕ : ∀ x y → x *ℕ y ≡ y *ℕ x
*-commℕ zero    y = sym (*-zeroʳℕ y)
*-commℕ (suc x) y = trans (cong (y +ℕ_) (*-commℕ x y)) (sym (*-sucℕ y x))

natOps : Ops Nat
natOps = record { _+_ = _+ℕ_; _*_ = _*ℕ_; 0# = 0 }

natLaws : Laws natOps
natLaws = record
  { +-assoc = +-assocℕ; +-comm = +-commℕ; +-identityʳ = +-identityʳℕ
  ; *-assoc = *-assocℕ; *-comm = *-commℕ; distribʳ = distribʳℕ; *-zeroˡ = λ _ → refl }

module NatCalculus = Calculus natOps natLaws

module LinearNat = Linear natOps

-- For example, the chain rule for a 1 × 2 and a 2 × 3 layer over ℕ.
chain-ℕ : ∀ (W₂ : Matrix Nat 1 2) (W₁ : Matrix Nat 2 3) x h →
  LinearNat.mv W₂ (LinearNat.mv W₁ (x LinearNat.⊕ h))
    ≡ LinearNat.mv W₂ (LinearNat.mv W₁ x) LinearNat.⊕ LinearNat.mv (LinearNat.mm W₂ W₁) h
chain-ℕ = NatCalculus.chain-rule

------------------------------------------------------------------------
-- A ReLU network over the integers

infixl 6 _+ℤ_
infixl 7 _*ℤ_

_⊖_ : Nat → Nat → Int
m     ⊖ zero  = pos m
zero  ⊖ suc n = negsuc n
suc m ⊖ suc n = m ⊖ n

negate : Int → Int
negate (pos zero)    = pos zero
negate (pos (suc n)) = negsuc n
negate (negsuc n)    = pos (suc n)

_+ℤ_ : Int → Int → Int
pos m    +ℤ pos n    = pos (m +ℕ n)
pos m    +ℤ negsuc n = m ⊖ suc n
negsuc m +ℤ pos n    = n ⊖ suc m
negsuc m +ℤ negsuc n = negsuc (suc (m +ℕ n))

_*ℤ_ : Int → Int → Int
pos m    *ℤ pos n    = pos (m *ℕ n)
pos m    *ℤ negsuc n = negate (pos (m *ℕ suc n))
negsuc m *ℤ pos n    = negate (pos (suc m *ℕ n))
negsuc m *ℤ negsuc n = pos (suc m *ℕ suc n)

intOps : Ops Int
intOps = record { _+_ = _+ℤ_; _*_ = _*ℤ_; 0# = pos 0 }

open Linear intOps using (_⊕_; mv; vm; mm)

data Activation : Set where
  relu linear : Activation

activate : ∀ {n} → Activation → Vec Int n → Vec Int n
activate linear v = v
activate relu   v = map r v
  where
    r : Int → Int
    r (pos n)    = pos n
    r (negsuc _) = pos 0

-- A dense layer from m inputs to n outputs.
record Dense (m n : Nat) : Set where
  constructor dense
  field
    weights    : Matrix Int n m
    bias       : Vec Int n
    activation : Activation

forward : ∀ {m n} → Dense m n → Vec Int m → Vec Int n
forward (dense W b f) x = activate f (mv W x ⊕ b)

-- A network from m inputs to k outputs; layers must fit to compose.
infixl 4 _▸_
data Network : Nat → Nat → Set where
  input : ∀ {n} → Network n n
  _▸_   : ∀ {m n k} → Network m n → Dense n k → Network m k

run : ∀ {m k} → Network m k → Vec Int m → Vec Int k
run input   x = x
run (N ▸ l) x = forward l (run N x)

-- h₁ = relu(x₁ + x₂), h₂ = relu(x₁ + x₂ − 1), and y = h₁ − 2·h₂.
xor-network : Network 2 1
xor-network =
  input
    ▸ dense ((pos 1 ∷ pos 1 ∷ []) ∷ (pos 1 ∷ pos 1 ∷ []) ∷ []) (pos 0 ∷ negsuc 0 ∷ []) relu
    ▸ dense ((pos 1 ∷ negsuc 1 ∷ []) ∷ []) (pos 0 ∷ []) linear

bit : Bool → Int
bit false = pos 0
bit true  = pos 1

xor : Bool → Bool → Bool
xor false b = b
xor true  false = true
xor true  true  = false

-- The network computes exclusive or on every input.
computes-xor : ∀ a b → run xor-network (bit a ∷ bit b ∷ []) ≡ bit (xor a b) ∷ []
computes-xor false false = refl
computes-xor false true  = refl
computes-xor true  false = refl
computes-xor true  true  = refl

-- Backpropagating the output gradient through the hidden layer's weights,
-- once through the product and once layer by layer.
W₁ : Matrix Int 2 2
W₁ = (pos 1 ∷ pos 1 ∷ []) ∷ (pos 1 ∷ pos 1 ∷ []) ∷ []

W₂ : Matrix Int 1 2
W₂ = (pos 1 ∷ negsuc 1 ∷ []) ∷ []

backward : vm (pos 1 ∷ []) (mm W₂ W₁) ≡ vm (vm (pos 1 ∷ []) W₂) W₁
backward = refl
