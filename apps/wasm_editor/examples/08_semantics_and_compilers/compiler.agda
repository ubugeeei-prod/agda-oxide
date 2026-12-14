module compiler where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A verified optimising compiler. A typed expression language with
-- variables, let, numbers, Booleans and conditionals is compiled to a
-- typed stack machine. The machine's code is indexed by the shapes of the
-- environment and the stack, so compiled code cannot underflow or mix up
-- numbers and Booleans. Two theorems are proved for every program:
--   * the compiler is correct: running the code pushes the value;
--   * the optimiser (constant folding and algebraic simplification)
--     preserves meaning,
-- and their composition gives a correct optimising compiler.

------------------------------------------------------------------------
-- Equality

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {x y u v p q} →
        x ≡ y → u ≡ v → p ≡ q → f x u p ≡ f y v q
cong₃ f refl refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

*-zeroʳ : ∀ n → n * 0 ≡ 0
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-identityʳ : ∀ n → n * 1 ≡ n
*-identityʳ zero    = refl
*-identityʳ (suc n) = cong suc (*-identityʳ n)

------------------------------------------------------------------------
-- Source language

data Ty : Set where
  nat bool : Ty

⟦_⟧ : Ty → Set
⟦ nat  ⟧ = Nat
⟦ bool ⟧ = Bool

Ctx : Set
Ctx = List Ty

-- Typed de Bruijn variables.
data _∋_ : Ctx → Ty → Set where
  here  : ∀ {Γ t}   → (t ∷ Γ) ∋ t
  there : ∀ {Γ s t} → Γ ∋ t → (s ∷ Γ) ∋ t

infixl 6 _⊕_
infixl 7 _⊗_
infix  4 _<ₑ_

data Expr (Γ : Ctx) : Ty → Set where
  lit           : Nat → Expr Γ nat
  bool          : Bool → Expr Γ bool
  var           : ∀ {t} → Γ ∋ t → Expr Γ t
  _⊕_ _⊗_       : Expr Γ nat → Expr Γ nat → Expr Γ nat
  _<ₑ_          : Expr Γ nat → Expr Γ nat → Expr Γ bool
  if_then_else_ : ∀ {t} → Expr Γ bool → Expr Γ t → Expr Γ t → Expr Γ t
  Let_In_       : ∀ {s t} → Expr Γ s → Expr (s ∷ Γ) t → Expr Γ t

-- Environments and stacks: lists of values whose types are given.
data Values : List Ty → Set where
  []  : Values []
  _∷_ : ∀ {t ts} → ⟦ t ⟧ → Values ts → Values (t ∷ ts)

lookup : ∀ {Γ t} → Values Γ → Γ ∋ t → ⟦ t ⟧
lookup (v ∷ vs) here      = v
lookup (v ∷ vs) (there x) = lookup vs x

choose : ∀ {A : Set} → Bool → A → A → A
choose true  x y = x
choose false x y = y

eval : ∀ {Γ t} → Expr Γ t → Values Γ → ⟦ t ⟧
eval (lit n)              ρ = n
eval (bool b)             ρ = b
eval (var x)              ρ = lookup ρ x
eval (a ⊕ b)              ρ = eval a ρ + eval b ρ
eval (a ⊗ b)              ρ = eval a ρ * eval b ρ
eval (a <ₑ b)             ρ = eval a ρ < eval b ρ
eval (if c then a else b) ρ = choose (eval c ρ) (eval a ρ) (eval b ρ)
eval (Let e In b)        ρ = eval b (eval e ρ ∷ ρ)

------------------------------------------------------------------------
-- Target machine

-- `Instr Γ σ Δ τ` turns environment shape Γ and stack shape σ into Δ and τ.
data Code : Ctx → List Ty → Ctx → List Ty → Set
data Instr : Ctx → List Ty → Ctx → List Ty → Set where
  PUSH   : ∀ {Γ σ t} → ⟦ t ⟧ → Instr Γ σ Γ (t ∷ σ)
  LOAD   : ∀ {Γ σ t} → Γ ∋ t → Instr Γ σ Γ (t ∷ σ)
  ADD    : ∀ {Γ σ} → Instr Γ (nat ∷ nat ∷ σ) Γ (nat ∷ σ)
  MUL    : ∀ {Γ σ} → Instr Γ (nat ∷ nat ∷ σ) Γ (nat ∷ σ)
  LESS   : ∀ {Γ σ} → Instr Γ (nat ∷ nat ∷ σ) Γ (bool ∷ σ)
  BRANCH : ∀ {Γ σ τ} → Code Γ σ Γ τ → Code Γ σ Γ τ → Instr Γ (bool ∷ σ) Γ τ
  ENTER  : ∀ {Γ σ s} → Instr Γ (s ∷ σ) (s ∷ Γ) σ    -- move the top into the environment
  LEAVE  : ∀ {Γ σ s} → Instr (s ∷ Γ) σ Γ σ          -- drop the innermost binding

infixr 5 _∷_
data Code where
  []  : ∀ {Γ σ} → Code Γ σ Γ σ
  _∷_ : ∀ {Γ σ Δ τ Θ υ} → Instr Γ σ Δ τ → Code Δ τ Θ υ → Code Γ σ Θ υ

State : Ctx → List Ty → Set
State Γ σ = Σ (Values Γ) (λ _ → Values σ)

exec     : ∀ {Γ σ Δ τ} → Code Γ σ Δ τ → Values Γ → Values σ → State Δ τ
continue : ∀ {Γ σ Δ τ} → Code Γ σ Δ τ → State Γ σ → State Δ τ

exec []                  ρ s           = ρ , s
exec (PUSH v ∷ k)        ρ s           = exec k ρ (v ∷ s)
exec (LOAD x ∷ k)        ρ s           = exec k ρ (lookup ρ x ∷ s)
exec (ADD ∷ k)           ρ (n ∷ m ∷ s) = exec k ρ (m + n ∷ s)
exec (MUL ∷ k)           ρ (n ∷ m ∷ s) = exec k ρ (m * n ∷ s)
exec (LESS ∷ k)          ρ (n ∷ m ∷ s) = exec k ρ ((m < n) ∷ s)
exec (BRANCH t e ∷ k)    ρ (b ∷ s)     = continue k (choose b (exec t ρ s) (exec e ρ s))
exec (ENTER ∷ k)         ρ (v ∷ s)     = exec k (v ∷ ρ) s
exec (LEAVE ∷ k)         (v ∷ ρ) s     = exec k ρ s

continue k (ρ , s) = exec k ρ s

------------------------------------------------------------------------
-- Compilation, in continuation-passing style: `compile e k` computes e
-- and continues with k. No code is ever appended, so no associativity
-- lemma about code is needed.

compile : ∀ {Γ σ t Δ τ} → Expr Γ t → Code Γ (t ∷ σ) Δ τ → Code Γ σ Δ τ
compile (lit n)              k = PUSH n ∷ k
compile (bool b)             k = PUSH b ∷ k
compile (var x)              k = LOAD x ∷ k
compile (a ⊕ b)              k = compile a (compile b (ADD ∷ k))
compile (a ⊗ b)              k = compile a (compile b (MUL ∷ k))
compile (a <ₑ b)             k = compile a (compile b (LESS ∷ k))
compile (if c then a else b) k = compile c (BRANCH (compile a []) (compile b []) ∷ k)
compile (Let e In b)        k = compile e (ENTER ∷ compile b (LEAVE ∷ k))

------------------------------------------------------------------------
-- Compiler correctness

choose-continue : ∀ {Γ σ Δ τ} (b : Bool) (k : Code Γ σ Δ τ) x y →
                  continue k (choose b x y) ≡ choose b (continue k x) (continue k y)
choose-continue true  k x y = refl
choose-continue false k x y = refl

correct : ∀ {Γ σ t Δ τ} (e : Expr Γ t) (k : Code Γ (t ∷ σ) Δ τ) ρ s →
          exec (compile e k) ρ s ≡ exec k ρ (eval e ρ ∷ s)
correct (lit n)  k ρ s = refl
correct (bool b) k ρ s = refl
correct (var x)  k ρ s = refl
correct (a ⊕ b)  k ρ s = trans (correct a _ ρ s) (correct b _ ρ _)
correct (a ⊗ b)  k ρ s = trans (correct a _ ρ s) (correct b _ ρ _)
correct (a <ₑ b) k ρ s = trans (correct a _ ρ s) (correct b _ ρ _)
correct (if c then a else b) k ρ s =
  trans (correct c _ ρ s)
    (trans (cong (continue k) (cong₂ (choose (eval c ρ)) (correct a [] ρ s) (correct b [] ρ s)))
           (helper (eval c ρ)))
  where
    helper : ∀ v → continue k (choose v (ρ , eval a ρ ∷ s) (ρ , eval b ρ ∷ s))
                 ≡ exec k ρ (choose v (eval a ρ) (eval b ρ) ∷ s)
    helper true  = refl
    helper false = refl
correct (Let e In b) k ρ s = trans (correct e _ ρ s) (correct b _ (eval e ρ ∷ ρ) s)

-- A whole program leaves its value on an empty stack.
top : ∀ {u σ} → Values (u ∷ σ) → ⟦ u ⟧
top (v ∷ _) = v

run : ∀ {Γ t} → Expr Γ t → Values Γ → ⟦ t ⟧
run e ρ = top (snd (exec (compile e []) ρ []))

run-correct : ∀ {Γ t} (e : Expr Γ t) ρ → run e ρ ≡ eval e ρ
run-correct e ρ = cong (λ st → top (snd st)) (correct e [] ρ [])

------------------------------------------------------------------------
-- Optimisation: smart constructors fold constants and apply the
-- identities 0 + e = e, e + 0 = e, 0 * e = 0, 1 * e = e, and their
-- mirror images. A view tells whether an expression is a literal.

data Lit? {Γ} : Expr Γ nat → Set where
  is-lit : ∀ n → Lit? (lit n)
  other  : ∀ e → Lit? e

lit? : ∀ {Γ} (e : Expr Γ nat) → Lit? e
lit? (lit n) = is-lit n
lit? e       = other e

plus : ∀ {Γ} → Expr Γ nat → Expr Γ nat → Expr Γ nat
plus a b with lit? a | lit? b
... | is-lit m       | is-lit n       = lit (m + n)
... | is-lit zero    | other b        = b
... | is-lit (suc m) | other b        = lit (suc m) ⊕ b
... | other a        | is-lit zero    = a
... | other a        | is-lit (suc n) = a ⊕ lit (suc n)
... | other a        | other b        = a ⊕ b

times : ∀ {Γ} → Expr Γ nat → Expr Γ nat → Expr Γ nat
times a b with lit? a | lit? b
... | is-lit m             | is-lit n             = lit (m * n)
... | is-lit zero          | other b              = lit 0
... | is-lit (suc zero)    | other b              = b
... | is-lit (suc (suc m)) | other b              = lit (suc (suc m)) ⊗ b
... | other a              | is-lit zero          = lit 0
... | other a              | is-lit (suc zero)    = a
... | other a              | is-lit (suc (suc n)) = a ⊗ lit (suc (suc n))
... | other a              | other b              = a ⊗ b

less : ∀ {Γ} → Expr Γ nat → Expr Γ nat → Expr Γ bool
less a b with lit? a | lit? b
... | is-lit m | is-lit n = bool (m < n)
... | is-lit m | other b  = lit m <ₑ b
... | other a  | is-lit n = a <ₑ lit n
... | other a  | other b  = a <ₑ b

-- A conditional on a known Boolean keeps only the branch it takes.
data Bool? {Γ} : Expr Γ bool → Set where
  is-bool : ∀ b → Bool? (bool b)
  other   : ∀ e → Bool? e

bool? : ∀ {Γ} (e : Expr Γ bool) → Bool? e
bool? (bool b) = is-bool b
bool? e        = other e

cond : ∀ {Γ t} → Expr Γ bool → Expr Γ t → Expr Γ t → Expr Γ t
cond c a b with bool? c
... | is-bool true  = a
... | is-bool false = b
... | other c       = if c then a else b

optimise : ∀ {Γ t} → Expr Γ t → Expr Γ t
optimise (lit n)              = lit n
optimise (bool b)             = bool b
optimise (var x)              = var x
optimise (a ⊕ b)              = plus (optimise a) (optimise b)
optimise (a ⊗ b)              = times (optimise a) (optimise b)
optimise (a <ₑ b)             = less (optimise a) (optimise b)
optimise (if c then a else b) = cond (optimise c) (optimise a) (optimise b)
optimise (Let e In b)        = Let optimise e In optimise b

------------------------------------------------------------------------
-- The optimiser preserves meaning

plus-sound : ∀ {Γ} (a b : Expr Γ nat) ρ → eval (plus a b) ρ ≡ eval a ρ + eval b ρ
plus-sound a b ρ with lit? a | lit? b
... | is-lit m       | is-lit n       = refl
... | is-lit zero    | other b        = refl
... | is-lit (suc m) | other b        = refl
... | other a        | is-lit zero    = sym (+-identityʳ (eval a ρ))
... | other a        | is-lit (suc n) = refl
... | other a        | other b        = refl

times-sound : ∀ {Γ} (a b : Expr Γ nat) ρ → eval (times a b) ρ ≡ eval a ρ * eval b ρ
times-sound a b ρ with lit? a | lit? b
... | is-lit m             | is-lit n             = refl
... | is-lit zero          | other b              = refl
... | is-lit (suc zero)    | other b              = sym (+-identityʳ (eval b ρ))
... | is-lit (suc (suc m)) | other b              = refl
... | other a              | is-lit zero          = sym (*-zeroʳ (eval a ρ))
... | other a              | is-lit (suc zero)    = sym (*-identityʳ (eval a ρ))
... | other a              | is-lit (suc (suc n)) = refl
... | other a              | other b              = refl

less-sound : ∀ {Γ} (a b : Expr Γ nat) ρ → eval (less a b) ρ ≡ (eval a ρ < eval b ρ)
less-sound a b ρ with lit? a | lit? b
... | is-lit m | is-lit n = refl
... | is-lit m | other b  = refl
... | other a  | is-lit n = refl
... | other a  | other b  = refl

cond-sound : ∀ {Γ t} (c : Expr Γ bool) (a b : Expr Γ t) ρ →
             eval (cond c a b) ρ ≡ choose (eval c ρ) (eval a ρ) (eval b ρ)
cond-sound c a b ρ with bool? c
... | is-bool true  = refl
... | is-bool false = refl
... | other c       = refl

optimise-sound : ∀ {Γ t} (e : Expr Γ t) ρ → eval (optimise e) ρ ≡ eval e ρ
optimise-sound (lit n)  ρ = refl
optimise-sound (bool b) ρ = refl
optimise-sound (var x)  ρ = refl
optimise-sound (a ⊕ b) ρ =
  trans (plus-sound (optimise a) (optimise b) ρ)
        (cong₂ _+_ (optimise-sound a ρ) (optimise-sound b ρ))
optimise-sound (a ⊗ b) ρ =
  trans (times-sound (optimise a) (optimise b) ρ)
        (cong₂ _*_ (optimise-sound a ρ) (optimise-sound b ρ))
optimise-sound (a <ₑ b) ρ =
  trans (less-sound (optimise a) (optimise b) ρ)
        (cong₂ _<_ (optimise-sound a ρ) (optimise-sound b ρ))
optimise-sound (if c then a else b) ρ =
  trans (cond-sound (optimise c) (optimise a) (optimise b) ρ)
        (cong₃ choose (optimise-sound c ρ) (optimise-sound a ρ) (optimise-sound b ρ))
optimise-sound (Let e In b) ρ =
  trans (cong (λ v → eval (optimise b) (v ∷ ρ)) (optimise-sound e ρ))
        (optimise-sound b (eval e ρ ∷ ρ))

------------------------------------------------------------------------
-- The optimising compiler is correct: a corollary of the two theorems.

compileOpt : ∀ {Γ σ t Δ τ} → Expr Γ t → Code Γ (t ∷ σ) Δ τ → Code Γ σ Δ τ
compileOpt e k = compile (optimise e) k

correct-opt : ∀ {Γ σ t Δ τ} (e : Expr Γ t) (k : Code Γ (t ∷ σ) Δ τ) ρ s →
              exec (compileOpt e k) ρ s ≡ exec k ρ (eval e ρ ∷ s)
correct-opt e k ρ s =
  trans (correct (optimise e) k ρ s) (cong (λ v → exec k ρ (v ∷ s)) (optimise-sound e ρ))

------------------------------------------------------------------------
-- Examples

-- let x = 2 * 3 in (if x < 10 then x * (1 + 0) else 0) + y, with y free.
program : Expr (nat ∷ []) nat
program =
  Let lit 2 ⊗ lit 3 In
    ((if var here <ₑ lit 10 then var here ⊗ (lit 1 ⊕ lit 0) else lit 0) ⊕ var (there here))

length : ∀ {Γ σ Δ τ} → Code Γ σ Δ τ → Nat
length []      = 0
length (_ ∷ k) = suc (length k)

value : run program (36 ∷ []) ≡ 42
value = refl

optimised-value : run (optimise program) (36 ∷ []) ≡ 42
optimised-value = refl

-- Folding shrinks the top-level code from 11 instructions to 9.
smaller : length (compile {σ = []} program []) ≡ 11
smaller = refl

smaller-optimised : length (compileOpt {σ = []} program []) ≡ 9
smaller-optimised = refl
