module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- A small imperative language. Loops are bounded: `repeat a c` runs `c`
-- as many times as `a` evaluates to before the loop. Every program
-- terminates, so commands denote total functions on stores. (General
-- `while` loops would need partial functions and least fixed points.)
Store : Set
Store = Nat → Nat

data AExp : Set where
  num     : Nat → AExp
  var     : Nat → AExp
  _⊕_ _⊗_ : AExp → AExp → AExp

data BExp : Set where
  _≐_ _≺_ : AExp → AExp → BExp

data Cmd : Set where
  skip   : Cmd
  _≔_    : Nat → AExp → Cmd
  _︔_    : Cmd → Cmd → Cmd
  if_then_else_ : BExp → Cmd → Cmd → Cmd
  repeat : AExp → Cmd → Cmd

infix  6 _≐_ _≺_
infixl 7 _⊕_
infixl 8 _⊗_
infix  5 _≔_
infixr 4 _︔_

-- Denotational semantics: each phrase means an Agda function.
𝒜 : AExp → Store → Nat
𝒜 (num n) σ = n
𝒜 (var x) σ = σ x
𝒜 (a ⊕ b) σ = 𝒜 a σ + 𝒜 b σ
𝒜 (a ⊗ b) σ = 𝒜 a σ * 𝒜 b σ

ℬ : BExp → Store → Bool
ℬ (a ≐ b) σ = 𝒜 a σ == 𝒜 b σ
ℬ (a ≺ b) σ = 𝒜 a σ < 𝒜 b σ

update : Store → Nat → Nat → Store
update σ x v y with y == x
... | true  = v
... | false = σ y

choose : ∀ {A : Set} → Bool → A → A → A
choose true  a b = a
choose false a b = b

iterate : Nat → (Store → Store) → Store → Store
iterate zero    f σ = σ
iterate (suc n) f σ = iterate n f (f σ)

𝒞 : Cmd → Store → Store
𝒞 skip                 σ = σ
𝒞 (x ≔ a)              σ = update σ x (𝒜 a σ)
𝒞 (c₁ ︔ c₂)            σ = 𝒞 c₂ (𝒞 c₁ σ)
𝒞 (if b then c₁ else c₂) σ = choose (ℬ b σ) (𝒞 c₁ σ) (𝒞 c₂ σ)
𝒞 (repeat a c)         σ = iterate (𝒜 a σ) (𝒞 c) σ

-- Operational semantics: a big-step evaluation relation.
infix 3 _,_⇓_
data _,_⇓_ : Cmd → Store → Store → Set
data Loop (c : Cmd) : Nat → Store → Store → Set

data _,_⇓_ where
  skip   : ∀ {σ} → skip , σ ⇓ σ
  assign : ∀ {x a σ} → (x ≔ a) , σ ⇓ update σ x (𝒜 a σ)
  seq    : ∀ {c₁ c₂ σ σ₁ σ₂} → c₁ , σ ⇓ σ₁ → c₂ , σ₁ ⇓ σ₂ → (c₁ ︔ c₂) , σ ⇓ σ₂
  if-t   : ∀ {b c₁ c₂ σ σ′} → ℬ b σ ≡ true → c₁ , σ ⇓ σ′ → (if b then c₁ else c₂) , σ ⇓ σ′
  if-f   : ∀ {b c₁ c₂ σ σ′} → ℬ b σ ≡ false → c₂ , σ ⇓ σ′ → (if b then c₁ else c₂) , σ ⇓ σ′
  loop   : ∀ {a c σ σ′} → Loop c (𝒜 a σ) σ σ′ → repeat a c , σ ⇓ σ′

data Loop c where
  done : ∀ {σ} → Loop c zero σ σ
  step : ∀ {n σ σ₁ σ₂} → c , σ ⇓ σ₁ → Loop c n σ₁ σ₂ → Loop c (suc n) σ σ₂

-- Soundness: whatever the operational semantics computes is the denotation.
sound      : ∀ {c σ σ′} → c , σ ⇓ σ′ → 𝒞 c σ ≡ σ′
sound-loop : ∀ {c n σ σ′} → Loop c n σ σ′ → iterate n (𝒞 c) σ ≡ σ′

sound skip        = refl
sound assign      = refl
sound (seq {c₂ = c₂} d₁ d₂) = trans (cong (𝒞 c₂) (sound d₁)) (sound d₂)
sound (if-t e d) rewrite e = sound d
sound (if-f e d) rewrite e = sound d
sound (loop l)    = sound-loop l

sound-loop done       = refl
sound-loop (step d l) rewrite sound d = sound-loop l

-- Adequacy: the denotation is always reached by an evaluation.
adequate : ∀ c σ → c , σ ⇓ 𝒞 c σ

loops : ∀ {c} → (∀ σ → c , σ ⇓ 𝒞 c σ) → ∀ n σ → Loop c n σ (iterate n (𝒞 c) σ)
loops     run zero    σ = done
loops {c} run (suc n) σ = step (run σ) (loops run n (𝒞 c σ))

branch : ∀ b c₁ c₂ σ (v : Bool) → ℬ b σ ≡ v →
         (if b then c₁ else c₂) , σ ⇓ choose v (𝒞 c₁ σ) (𝒞 c₂ σ)
branch b c₁ c₂ σ true  e = if-t e (adequate c₁ σ)
branch b c₁ c₂ σ false e = if-f e (adequate c₂ σ)

adequate skip                   σ = skip
adequate (x ≔ a)                σ = assign
adequate (c₁ ︔ c₂)              σ = seq (adequate c₁ σ) (adequate c₂ (𝒞 c₁ σ))
adequate (if b then c₁ else c₂) σ = branch b c₁ c₂ σ (ℬ b σ) refl
adequate (repeat a c)           σ = loop (loops (adequate c) (𝒜 a σ) σ)

-- Together: evaluation is deterministic, because both results are 𝒞 c σ.
deterministic : ∀ {c σ σ₁ σ₂} → c , σ ⇓ σ₁ → c , σ ⇓ σ₂ → σ₁ ≡ σ₂
deterministic d₁ d₂ = trans (sym (sound d₁)) (sound d₂)

-- Factorial of the input in variable 2, accumulated in variable 0.
factorial : Cmd
factorial = 0 ≔ num 1 ︔ 1 ≔ num 1 ︔
            repeat (var 2) (0 ≔ var 0 ⊗ var 1 ︔ 1 ≔ var 1 ⊕ num 1)

input : Store
input 2 = 5
input _ = 0

computes : 𝒞 factorial input 0 ≡ 120
computes = refl

-- The run that the operational semantics performs, as a derivation.
evaluation : factorial , input ⇓ 𝒞 factorial input
evaluation = adequate factorial input
