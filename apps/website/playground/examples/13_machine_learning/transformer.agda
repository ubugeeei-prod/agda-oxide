module transformer where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Float using (Float; primFloatPlus; primFloatMinus; primFloatTimes; primFloatDiv; primFloatLess)

-- A transformer block, typed by its dimensions: n tokens of width d,
-- queries and keys of width k, and a feed-forward layer of width h. The
-- sequence length is part of the type, so the block maps n tokens to n
-- tokens, and a matrix of the wrong shape does not type-check.
--
-- Attention of a query q over key–value pairs (kⱼ, vⱼ) is
--   Σⱼ softmax(⟨q, k⟩)ⱼ · vⱼ  with  softmax(s)ⱼ = e(sⱼ) / Σᵢ e(sᵢ),
-- over any commutative semiring with an exponential e and a reciprocal.
--
-- Proved, for every commutative semiring and every e and reciprocal:
-- attention is invariant under any permutation of its key–value pairs, so
-- self-attention, and the whole block, is permutation-equivariant: a
-- permutation of the input tokens permutes the outputs in the same way.
-- This is why transformers need positional encodings.
--
-- Computed: one block in floating point, where e is approximated from
-- + × ÷. Floating-point addition is not associative, so there the
-- equivariance holds up to rounding, which is what is checked.
--
-- This is the architecture only. Its weights are chosen by hand; nothing
-- here is trained, and it is not a language model.

infixr 5 _∷_
infix  4 _↭_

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

map-cong : ∀ {A B : Set} {n} {f g : A → B} → (∀ x → f x ≡ g x) → (xs : Vec A n) →
  map f xs ≡ map g xs
map-cong e []       = refl
map-cong e (x ∷ xs) = cong₂ _∷_ (e x) (map-cong e xs)

Matrix : Set → Nat → Nat → Set
Matrix A m n = Vec (Vec A n) m

------------------------------------------------------------------------
-- Permutations of sequences

-- ys is xs with x inserted somewhere.
data Insert {A : Set} (x : A) : ∀ {n} → Vec A n → Vec A (suc n) → Set where
  here  : ∀ {n} {xs : Vec A n} → Insert x xs (x ∷ xs)
  there : ∀ {n y} {xs : Vec A n} {ys} → Insert x xs ys → Insert x (y ∷ xs) (y ∷ ys)

data _↭_ {A : Set} : ∀ {n} → Vec A n → Vec A n → Set where
  []  : [] ↭ []
  _∷_ : ∀ {n x} {xs zs : Vec A n} {ys} → Insert x zs ys → xs ↭ zs → x ∷ xs ↭ ys

map-insert : ∀ {A B : Set} (g : A → B) {n x} {xs : Vec A n} {ys} →
  Insert x xs ys → Insert (g x) (map g xs) (map g ys)
map-insert g here      = here
map-insert g (there i) = there (map-insert g i)

map-↭ : ∀ {A B : Set} (g : A → B) {n} {xs ys : Vec A n} → xs ↭ ys → map g xs ↭ map g ys
map-↭ g []      = []
map-↭ g (i ∷ p) = map-insert g i ∷ map-↭ g p

≡-↭ : ∀ {A : Set} {n} {xs ys zs : Vec A n} → xs ≡ ys → ys ↭ zs → xs ↭ zs
≡-↭ refl p = p

-- Folding a commutative, associative operation ignores the order.
module Commutative {M : Set} (_∙_ : M → M → M) (ε : M)
  (assoc : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c))
  (comm : ∀ a b → a ∙ b ≡ b ∙ a) where

  sum : ∀ {A : Set} {n} → (A → M) → Vec A n → M
  sum f []       = ε
  sum f (x ∷ xs) = f x ∙ sum f xs

  left-comm : ∀ a b c → a ∙ (b ∙ c) ≡ b ∙ (a ∙ c)
  left-comm a b c =
    trans (sym (assoc a b c)) (trans (cong (_∙ c) (comm a b)) (assoc b a c))

  sum-insert : ∀ {A : Set} (f : A → M) {n x} {xs : Vec A n} {ys} →
    Insert x xs ys → sum f ys ≡ f x ∙ sum f xs
  sum-insert f here = refl
  sum-insert f {x = x} (there {y = y} {xs = xs} i) =
    trans (cong (f y ∙_) (sum-insert f i)) (left-comm (f y) (f x) (sum f xs))

  sum-↭ : ∀ {A : Set} (f : A → M) {n} {xs ys : Vec A n} → xs ↭ ys → sum f xs ≡ sum f ys
  sum-↭ f []                        = refl
  sum-↭ f (_∷_ {x = x} i p) = trans (cong (f x ∙_) (sum-↭ f p)) (sym (sum-insert f i))

------------------------------------------------------------------------
-- The block, for any semiring operations

record Ops (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  field
    _+_ _*_ : A → A → A
    0#      : A
    e recip : A → A
    σ       : A → A

module Block {A : Set} (O : Ops A) where
  open Ops O using (_+_; _*_; 0#; e; recip; σ)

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

  mv : ∀ {m n} → Matrix A m n → Vec A n → Vec A m
  mv W x = map (λ row → dot row x) W

  -- Sums of scalars and of vectors.
  Σ : ∀ {B : Set} {n} → (B → A) → Vec B n → A
  Σ f []       = 0#
  Σ f (x ∷ xs) = f x + Σ f xs

  Σv : ∀ {B : Set} {n m} → (B → Vec A m) → Vec B n → Vec A m
  Σv {m = m} f []       = zeros m
  Σv         f (x ∷ xs) = f x ⊕ Σv f xs

  record KV (k v : Nat) : Set where
    constructor _↦_
    field
      key   : Vec A k
      value : Vec A v
  open KV using (key; value)

  -- Softmax attention of one query over m key–value pairs.
  attend : ∀ {k v m} → Vec A k → Vec (KV k v) m → Vec A v
  attend q kvs =
    recip (Σ (λ kv → e (dot q (key kv))) kvs) • Σv (λ kv → e (dot q (key kv)) • value kv) kvs

  -- The attention weights themselves, for inspection.
  weights : ∀ {k v m} → Vec A k → Vec (KV k v) m → Vec A m
  weights q kvs = map (λ kv → e (dot q (key kv)) * recip (Σ (λ kv → e (dot q (key kv))) kvs)) kvs

  -- Self-attention: each token's query attends over every token's key and
  -- value, and the result is combined with the token by post.
  self-attention : ∀ {T U : Set} {k v n} →
    (T → Vec A k) → (T → KV k v) → (T → Vec A v → U) → Vec T n → Vec U n
  self-attention query kv post X = map (λ x → post x (attend (query x) (map kv X))) X

  -- One transformer block: attention with a residual connection, then a
  -- feed-forward layer with a residual connection.
  record Parameters (d k h : Nat) : Set where
    field
      Wq Wk : Matrix A k d
      Wv    : Matrix A d d
      W₁    : Matrix A h d
      W₂    : Matrix A d h
  open Parameters using (Wq; Wk; Wv; W₁; W₂)

  query : ∀ {d k h} → Parameters d k h → Vec A d → Vec A k
  query P = mv (Wq P)

  key-value : ∀ {d k h} → Parameters d k h → Vec A d → KV k d
  key-value P x = mv (Wk P) x ↦ mv (Wv P) x

  -- The residual connections around attention and the feed-forward layer.
  residual : ∀ {d k h} → Parameters d k h → Vec A d → Vec A d → Vec A d
  residual P x a = let y = x ⊕ a in y ⊕ mv (W₂ P) (map σ (mv (W₁ P) y))

  block : ∀ {d k h n} → Parameters d k h → Matrix A n d → Matrix A n d
  block P = self-attention (query P) (key-value P) (residual P)

------------------------------------------------------------------------
-- Permutation equivariance, in every commutative semiring

record Laws {A : Set} (O : Ops A) : Set where
  open Ops O using (_+_; _*_; 0#)
  field
    +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm  : ∀ x y → x + y ≡ y + x

module Equivariance {A : Set} (O : Ops A) (L : Laws O) where
  open Ops O using (_+_; 0#; recip)
  open Laws L using (+-assoc; +-comm)
  open Block O
    using (zeros; _⊕_; _•_; Σ; Σv; KV; attend; self-attention; Parameters; block;
           query; key-value; residual)

  ⊕-assoc : ∀ {n} (u v w : Vec A n) → (u ⊕ v) ⊕ w ≡ u ⊕ (v ⊕ w)
  ⊕-assoc []      []      []      = refl
  ⊕-assoc (a ∷ u) (b ∷ v) (c ∷ w) = cong₂ _∷_ (+-assoc a b c) (⊕-assoc u v w)

  ⊕-comm : ∀ {n} (u v : Vec A n) → u ⊕ v ≡ v ⊕ u
  ⊕-comm []      []      = refl
  ⊕-comm (a ∷ u) (b ∷ v) = cong₂ _∷_ (+-comm a b) (⊕-comm u v)

  module Scalars = Commutative _+_ 0# +-assoc +-comm
  module Vectors {m : Nat} = Commutative (_⊕_ {m}) (zeros m) ⊕-assoc ⊕-comm

  Σ-↭ : ∀ {B : Set} (f : B → A) {n} {xs ys : Vec B n} → xs ↭ ys → Σ f xs ≡ Σ f ys
  Σ-↭ f {xs = xs} {ys} p = trans (same f xs) (trans (Scalars.sum-↭ f p) (sym (same f ys)))
    where
      same : ∀ {B : Set} (f : B → A) {n} (xs : Vec B n) → Σ f xs ≡ Scalars.sum f xs
      same f []       = refl
      same f (x ∷ xs) = cong (f x +_) (same f xs)

  Σv-↭ : ∀ {B : Set} {m} (f : B → Vec A m) {n} {xs ys : Vec B n} → xs ↭ ys → Σv f xs ≡ Σv f ys
  Σv-↭ {m = m} f {xs = xs} {ys} p =
    trans (same f xs) (trans (Vectors.sum-↭ f p) (sym (same f ys)))
    where
      same : ∀ {B : Set} (f : B → Vec A m) {n} (xs : Vec B n) → Σv f xs ≡ Vectors.sum f xs
      same f []       = refl
      same f (x ∷ xs) = cong (f x ⊕_) (same f xs)

  -- Attention does not see the order of its key–value pairs.
  attend-↭ : ∀ {k v m} (q : Vec A k) {kvs kvs′ : Vec (KV k v) m} → kvs ↭ kvs′ →
    attend q kvs ≡ attend q kvs′
  attend-↭ q p = cong₂ (λ s u → recip s • u) (Σ-↭ _ p) (Σv-↭ _ p)

  -- Permuting the tokens permutes the outputs of self-attention.
  equivariant : ∀ {T U : Set} {k v n} (q : T → Vec A k) (kv : T → KV k v)
    (post : T → Vec A v → U) {X Y : Vec T n} → X ↭ Y →
    self-attention q kv post X ↭ self-attention q kv post Y
  equivariant q kv post {X} {Y} p =
    ≡-↭ (map-cong (λ x → cong (post x) (attend-↭ (q x) (map-↭ kv p))) X)
        (map-↭ (λ x → post x (attend (q x) (map kv Y))) p)

  -- And so does the whole block.
  block-equivariant : ∀ {d k h n} (P : Parameters d k h) {X Y : Matrix A n d} → X ↭ Y →
    block P X ↭ block P Y
  block-equivariant P = equivariant (query P) (key-value P) (residual P)

------------------------------------------------------------------------
-- A block in floating point, computed

-- eᶻ as (1 + z/1024)¹⁰²⁴, by ten squarings.
exp : Float → Float
exp z = square¹⁰ (primFloatPlus 1.0 (primFloatDiv z 1024.0))
  where
    sq : Float → Float
    sq u = primFloatTimes u u
    square¹⁰ : Float → Float
    square¹⁰ u = sq (sq (sq (sq (sq (sq (sq (sq (sq (sq u)))))))))

float : Ops Float
float = record
  { _+_ = primFloatPlus; _*_ = primFloatTimes; 0# = 0.0
  ; e = exp; recip = primFloatDiv 1.0
  ; σ = λ x → if primFloatLess x 0.0 then 0.0 else x }
  where
    if_then_else_ : Bool → Float → Float → Float
    if true  then a else b = a
    if false then a else b = b

open Block float using (Parameters; block; weights; query; key-value)

parameters : Parameters 2 2 3
parameters = record
  { Wq = (1.0 ∷ 0.0 ∷ []) ∷ (0.0 ∷ 1.0 ∷ []) ∷ []
  ; Wk = (0.5 ∷ 0.5 ∷ []) ∷ (0.5 ∷ -0.5 ∷ []) ∷ []
  ; Wv = (1.0 ∷ 1.0 ∷ []) ∷ (0.0 ∷ 1.0 ∷ []) ∷ []
  ; W₁ = (1.0 ∷ 0.0 ∷ []) ∷ (0.0 ∷ 1.0 ∷ []) ∷ (1.0 ∷ -1.0 ∷ []) ∷ []
  ; W₂ = (0.25 ∷ 0.0 ∷ 0.5 ∷ []) ∷ (0.0 ∷ 0.25 ∷ -0.5 ∷ []) ∷ [] }

tokens permuted : Matrix Float 3 2
tokens   = (1.0 ∷ 0.0 ∷ []) ∷ (0.0 ∷ 1.0 ∷ []) ∷ (1.0 ∷ 1.0 ∷ []) ∷ []
permuted = (1.0 ∷ 1.0 ∷ []) ∷ (1.0 ∷ 0.0 ∷ []) ∷ (0.0 ∷ 1.0 ∷ []) ∷ []

-- permuted moves the last token to the front.
permutation : tokens ↭ permuted
permutation = there here ∷ (there here ∷ (here ∷ []))

_&&_ : Bool → Bool → Bool
true  && b = b
false && b = false

close : Float → Float → Bool
close a b = primFloatLess (primFloatMinus a b) 1.0e-12 && primFloatLess (primFloatMinus b a) 1.0e-12

closeV : ∀ {n} → Vec Float n → Vec Float n → Bool
closeV []      []      = true
closeV (a ∷ u) (b ∷ v) = close a b && closeV u v

closeM : ∀ {m n} → Matrix Float m n → Matrix Float m n → Bool
closeM []      []      = true
closeM (a ∷ U) (b ∷ V) = closeV a b && closeM U V

rotate : ∀ {A : Set} → Vec A 3 → Vec A 3
rotate (a ∷ b ∷ c ∷ []) = c ∷ a ∷ b ∷ []

-- The block's output on the permuted tokens is its output permuted, up to
-- rounding.
equivariant-float : closeM (block parameters permuted) (rotate (block parameters tokens)) ≡ true
equivariant-float = refl

-- The first token's attention weights sum to 1, up to rounding.
sum3 : Vec Float 3 → Float
sum3 (a ∷ b ∷ c ∷ []) = primFloatPlus a (primFloatPlus b c)

normalised :
  close (sum3 (weights (query parameters (1.0 ∷ 0.0 ∷ [])) (map (key-value parameters) tokens)))
        1.0 ≡ true
normalised = refl
