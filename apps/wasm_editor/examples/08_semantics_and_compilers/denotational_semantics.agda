module denotational_semantics where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Three semantics for one small imperative language, and proofs that
-- they agree:
--   * a denotational semantics 𝒞, mapping each command to a function on
--     stores;
--   * a big-step semantics c , σ ⇓ σ′, relating a command to its final
--     store;
--   * a small-step semantics ⟨ c , σ ⟩ ⟶ ⟨ c′ , σ′ ⟩, a transition system.
-- The big-step semantics is sound and adequate for the denotation, the
-- small-step semantics is equivalent to the big-step one, and therefore
-- all three agree. Determinism of both operational semantics and some
-- program equivalences follow from the denotation.

------------------------------------------------------------------------
-- Equality

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Syntax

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

------------------------------------------------------------------------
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

------------------------------------------------------------------------
-- Big-step operational semantics: an evaluation relation.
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

------------------------------------------------------------------------
-- Big-step evaluation agrees with the denotation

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

------------------------------------------------------------------------
-- Small-step operational semantics

-- A bounded loop unfolds into that many copies of its body.
copies : Nat → Cmd → Cmd
copies zero    c = skip
copies (suc n) c = c ︔ copies n c

infix 3 ⟨_,_⟩⟶⟨_,_⟩
data ⟨_,_⟩⟶⟨_,_⟩ : Cmd → Store → Cmd → Store → Set where
  assign   : ∀ {x a σ} → ⟨ x ≔ a , σ ⟩⟶⟨ skip , update σ x (𝒜 a σ) ⟩
  seq-skip : ∀ {c σ} → ⟨ skip ︔ c , σ ⟩⟶⟨ c , σ ⟩
  seq-step : ∀ {c₁ c₁′ c₂ σ σ′} → ⟨ c₁ , σ ⟩⟶⟨ c₁′ , σ′ ⟩ →
             ⟨ c₁ ︔ c₂ , σ ⟩⟶⟨ c₁′ ︔ c₂ , σ′ ⟩
  if-t     : ∀ {b c₁ c₂ σ} → ℬ b σ ≡ true  → ⟨ if b then c₁ else c₂ , σ ⟩⟶⟨ c₁ , σ ⟩
  if-f     : ∀ {b c₁ c₂ σ} → ℬ b σ ≡ false → ⟨ if b then c₁ else c₂ , σ ⟩⟶⟨ c₂ , σ ⟩
  unroll   : ∀ {a c σ} → ⟨ repeat a c , σ ⟩⟶⟨ copies (𝒜 a σ) c , σ ⟩

-- The reflexive, transitive closure.
infix  3 ⟨_,_⟩⟶*⟨_,_⟩
infixr 5 _◅_
data ⟨_,_⟩⟶*⟨_,_⟩ : Cmd → Store → Cmd → Store → Set where
  ε   : ∀ {c σ} → ⟨ c , σ ⟩⟶*⟨ c , σ ⟩
  _◅_ : ∀ {c σ c′ σ′ c″ σ″} → ⟨ c , σ ⟩⟶⟨ c′ , σ′ ⟩ → ⟨ c′ , σ′ ⟩⟶*⟨ c″ , σ″ ⟩ →
        ⟨ c , σ ⟩⟶*⟨ c″ , σ″ ⟩

infixr 5 _◅◅_
_◅◅_ : ∀ {c σ c′ σ′ c″ σ″} → ⟨ c , σ ⟩⟶*⟨ c′ , σ′ ⟩ → ⟨ c′ , σ′ ⟩⟶*⟨ c″ , σ″ ⟩ →
       ⟨ c , σ ⟩⟶*⟨ c″ , σ″ ⟩
ε        ◅◅ q = q
(s ◅ p)  ◅◅ q = s ◅ (p ◅◅ q)

-- Steps of the first command of a sequence are steps of the sequence.
seq* : ∀ {c₁ c₁′ c₂ σ σ′} → ⟨ c₁ , σ ⟩⟶*⟨ c₁′ , σ′ ⟩ →
       ⟨ c₁ ︔ c₂ , σ ⟩⟶*⟨ c₁′ ︔ c₂ , σ′ ⟩
seq* ε       = ε
seq* (s ◅ p) = seq-step s ◅ seq* p

-- Progress: a command other than skip can always take a step.
data Progress (c : Cmd) (σ : Store) : Set where
  finished : c ≡ skip → Progress c σ
  steps    : ∀ c′ σ′ → ⟨ c , σ ⟩⟶⟨ c′ , σ′ ⟩ → Progress c σ

progress : ∀ c σ → Progress c σ
progress skip       σ = finished refl
progress (x ≔ a)    σ = steps _ _ assign
progress (c₁ ︔ c₂) σ with progress c₁ σ
... | finished refl   = steps _ _ seq-skip
... | steps c′ σ′ s   = steps _ _ (seq-step s)
progress (if b then c₁ else c₂) σ = decide (ℬ b σ) refl
  where
    decide : ∀ v → ℬ b σ ≡ v → Progress (if b then c₁ else c₂) σ
    decide true  e = steps _ _ (if-t e)
    decide false e = steps _ _ (if-f e)
progress (repeat a c) σ = steps _ _ unroll

------------------------------------------------------------------------
-- Big-step and small-step semantics are equivalent

-- From big steps to small steps.
big⇒small      : ∀ {c σ σ′} → c , σ ⇓ σ′ → ⟨ c , σ ⟩⟶*⟨ skip , σ′ ⟩
big⇒small-loop : ∀ {c n σ σ′} → Loop c n σ σ′ → ⟨ copies n c , σ ⟩⟶*⟨ skip , σ′ ⟩

big⇒small skip         = ε
big⇒small assign       = assign ◅ ε
big⇒small (seq d₁ d₂)  = seq* (big⇒small d₁) ◅◅ seq-skip ◅ big⇒small d₂
big⇒small (if-t e d)   = if-t e ◅ big⇒small d
big⇒small (if-f e d)   = if-f e ◅ big⇒small d
big⇒small (loop l)     = unroll ◅ big⇒small-loop l

big⇒small-loop done       = ε
big⇒small-loop (step d l) = seq* (big⇒small d) ◅◅ seq-skip ◅ big⇒small-loop l

-- From small steps to big steps: a step backwards preserves evaluation.
copies⇒loop : ∀ {c} n {σ σ′} → copies n c , σ ⇓ σ′ → Loop c n σ σ′
copies⇒loop zero    skip        = done
copies⇒loop (suc n) (seq d₁ d₂) = step d₁ (copies⇒loop n d₂)

expand : ∀ {c σ c′ σ′ τ} → ⟨ c , σ ⟩⟶⟨ c′ , σ′ ⟩ → c′ , σ′ ⇓ τ → c , σ ⇓ τ
expand assign       skip        = assign
expand seq-skip     d           = seq skip d
expand (seq-step s) (seq d₁ d₂) = seq (expand s d₁) d₂
expand (if-t e)     d           = if-t e d
expand (if-f e)     d           = if-f e d
expand (unroll {a = a} {σ = σ}) d = loop (copies⇒loop (𝒜 a σ) d)

small⇒big : ∀ {c σ σ′} → ⟨ c , σ ⟩⟶*⟨ skip , σ′ ⟩ → c , σ ⇓ σ′
small⇒big ε       = skip
small⇒big (s ◅ p) = expand s (small⇒big p)

------------------------------------------------------------------------
-- All three semantics agree

-- Every command runs to its denotation in small steps …
runs : ∀ c σ → ⟨ c , σ ⟩⟶*⟨ skip , 𝒞 c σ ⟩
runs c σ = big⇒small (adequate c σ)

-- … and any terminating run ends in the denotation.
small-sound : ∀ {c σ σ′} → ⟨ c , σ ⟩⟶*⟨ skip , σ′ ⟩ → 𝒞 c σ ≡ σ′
small-sound p = sound (small⇒big p)

-- Hence the final store of a small-step run is unique.
small-deterministic : ∀ {c σ σ₁ σ₂} →
  ⟨ c , σ ⟩⟶*⟨ skip , σ₁ ⟩ → ⟨ c , σ ⟩⟶*⟨ skip , σ₂ ⟩ → σ₁ ≡ σ₂
small-deterministic p q = trans (sym (small-sound p)) (small-sound q)

-- A single step preserves the meaning of the configuration.
step-preserves : ∀ {c σ c′ σ′} → ⟨ c , σ ⟩⟶⟨ c′ , σ′ ⟩ → 𝒞 c σ ≡ 𝒞 c′ σ′
step-preserves {c′ = c′} {σ′} s = sound (expand s (adequate c′ σ′))

------------------------------------------------------------------------
-- Program equivalences, proved with the denotation

iterate-+ : ∀ m n f σ → iterate (m + n) f σ ≡ iterate n f (iterate m f σ)
iterate-+ zero    n f σ = refl
iterate-+ (suc m) n f σ = iterate-+ m n f (f σ)

-- Sequencing is associative and skip is its unit, at every store.
seq-assoc : ∀ c₁ c₂ c₃ σ → 𝒞 ((c₁ ︔ c₂) ︔ c₃) σ ≡ 𝒞 (c₁ ︔ (c₂ ︔ c₃)) σ
seq-assoc c₁ c₂ c₃ σ = refl

skip-unit : ∀ c σ → 𝒞 (skip ︔ c) σ ≡ 𝒞 c σ
skip-unit c σ = refl

-- Two bounded loops in a row run as one loop with the summed count.
repeat-+ : ∀ m n c σ → 𝒞 (repeat (num (m + n)) c) σ ≡ 𝒞 (repeat (num m) c ︔ repeat (num n) c) σ
repeat-+ m n c σ = iterate-+ m n (𝒞 c) σ

-- A conditional with equal branches is its branch.
if-same : ∀ b c σ → 𝒞 (if b then c else c) σ ≡ 𝒞 c σ
if-same b c σ with ℬ b σ
... | true  = refl
... | false = refl

------------------------------------------------------------------------
-- Example

-- Factorial of the input in variable 2, accumulated in variable 0.
factorial : Cmd
factorial = 0 ≔ num 1 ︔ 1 ≔ num 1 ︔
            repeat (var 2) (0 ≔ var 0 ⊗ var 1 ︔ 1 ≔ var 1 ⊕ num 1)

input : Store
input 2 = 5
input _ = 0

computes : 𝒞 factorial input 0 ≡ 120
computes = refl

-- The run that the operational semantics performs, as a derivation, and
-- the same run as a sequence of small steps.
evaluation : factorial , input ⇓ 𝒞 factorial input
evaluation = adequate factorial input

transitions : ⟨ factorial , input ⟩⟶*⟨ skip , 𝒞 factorial input ⟩
transitions = runs factorial input
