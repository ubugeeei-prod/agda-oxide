{-# OPTIONS --safe --without-K #-}

module context_quantities where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Quantity soundness for `--erasure`. Each variable of the context is
-- erased (@0) or runtime (@ω). Runtime code may use only runtime
-- variables. Erased positions, such as a type annotation or the bound
-- value of an erased let, may use every variable. Erasing those positions
-- then leaves a program whose value never depends on an erased variable.
module Quantities where
  data Quantity : Set where
    erased runtime : Quantity

  -- The mode in which an expression is checked.
  data Mode : Set where
    compile-time run-time : Mode

  -- The mode of a binding's value under a binder of quantity q.
  under : Mode → Quantity → Mode
  under run-time runtime = run-time
  under _ _ = compile-time

  data Expr : Set where
    var : ℕ → Expr
    lit : ℕ → Expr
    succ : Expr → Expr
    -- case on a natural: zero branch, and a successor branch binding the
    -- predecessor at runtime quantity
    case : Expr → Expr → Expr → Expr
    -- let @q x = bound in body
    bind : Quantity → Expr → Expr → Expr
    -- (value : type): the type is an erased position
    annotate : Expr → Expr → Expr

  Context : Set
  Context = List Quantity

  -- Uses m Γ e: e uses its variables as mode m allows.
  data Uses : Mode → Context → Expr → Set where
    here-runtime : ∀ {m Γ} → Uses m (runtime ∷ Γ) (var zero)
    here-erased : ∀ {q Γ} → Uses compile-time (q ∷ Γ) (var zero)
    there : ∀ {m q Γ i} → Uses m Γ (var i) → Uses m (q ∷ Γ) (var (suc i))
    lit : ∀ {m Γ n} → Uses m Γ (lit n)
    succ : ∀ {m Γ e} → Uses m Γ e → Uses m Γ (succ e)
    case : ∀ {m Γ e z s} → Uses m Γ e → Uses m Γ z → Uses m (runtime ∷ Γ) s →
      Uses m Γ (case e z s)
    bind : ∀ {m Γ q e b} → Uses (under m q) Γ e → Uses m (q ∷ Γ) b → Uses m Γ (bind q e b)
    annotate : ∀ {m Γ v t} → Uses m Γ v → Uses compile-time Γ t → Uses m Γ (annotate v t)

  Env : Set
  Env = List ℕ

  value-of : Env → ℕ → ℕ
  value-of [] _ = zero
  value-of (v ∷ _) zero = v
  value-of (_ ∷ ρ) (suc i) = value-of ρ i

  mutual
    eval : Env → Expr → ℕ
    eval ρ (var i) = value-of ρ i
    eval ρ (lit n) = n
    eval ρ (succ e) = suc (eval ρ e)
    eval ρ (case e z s) = branch ρ (eval ρ e) z s
    eval ρ (bind _ e b) = eval (eval ρ e ∷ ρ) b
    eval ρ (annotate v _) = eval ρ v

    branch : Env → ℕ → Expr → Expr → ℕ
    branch ρ zero z s = eval ρ z
    branch ρ (suc n) z s = eval (n ∷ ρ) s

  -- Remove the erased positions of runtime code: an erased binding binds
  -- zero and an annotation loses its type.
  erase : Expr → Expr
  erase (var i) = var i
  erase (lit n) = lit n
  erase (succ e) = succ (erase e)
  erase (case e z s) = case (erase e) (erase z) (erase s)
  erase (bind erased e b) = bind erased (lit zero) (erase b)
  erase (bind runtime e b) = bind runtime (erase e) (erase b)
  erase (annotate v _) = erase v

  -- Two environments agree on the runtime variables of Γ.
  data Agree : Context → Env → Env → Set where
    [] : Agree [] [] []
    runtime : ∀ {Γ ρ σ v} → Agree Γ ρ σ → Agree (runtime ∷ Γ) (v ∷ ρ) (v ∷ σ)
    erased : ∀ {Γ ρ σ v w} → Agree Γ ρ σ → Agree (erased ∷ Γ) (v ∷ ρ) (w ∷ σ)

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  value-of-agrees : ∀ {Γ ρ σ i} → Agree Γ ρ σ → Uses run-time Γ (var i) → value-of ρ i ≡ value-of σ i
  value-of-agrees (runtime _) here-runtime = refl
  value-of-agrees (runtime a) (there u) = value-of-agrees a u
  value-of-agrees (erased a) (there u) = value-of-agrees a u

  -- The erased program, run on one environment, computes what the source
  -- program computes on any environment that agrees on runtime variables.
  mutual
    sound : ∀ {Γ ρ σ e} → Uses run-time Γ e → Agree Γ ρ σ → eval ρ (erase e) ≡ eval σ e
    sound u@here-runtime a = value-of-agrees a u
    sound u@(there _) a = value-of-agrees a u
    sound lit a = refl
    sound (succ u) a = cong-suc (sound u a)
    sound (case {e = e} ue uz us) a = branch-sound {e = e} ue uz us a (sound ue a)
    sound (bind {q = runtime} {e = e} ue ub) a = bind-runtime {e = e} ub a (sound ue a)
    sound (bind {q = erased} _ ub) a = sound ub (erased a)
    sound (annotate uv _) a = sound uv a

    branch-sound : ∀ {Γ ρ σ e z s} → Uses run-time Γ e → Uses run-time Γ z →
      Uses run-time (runtime ∷ Γ) s → Agree Γ ρ σ → eval ρ (erase e) ≡ eval σ e →
      branch ρ (eval ρ (erase e)) (erase z) (erase s) ≡ branch σ (eval σ e) z s
    branch-sound {ρ = ρ} {σ} {e} ue uz us a same with eval ρ (erase e) | eval σ e
    branch-sound _ uz us a refl | zero | .zero = sound uz a
    branch-sound _ uz us a refl | suc n | .(suc n) = sound us (runtime a)

    bind-runtime : ∀ {Γ ρ σ e b} → Uses run-time (runtime ∷ Γ) b → Agree Γ ρ σ →
      eval ρ (erase e) ≡ eval σ e → eval (eval ρ (erase e) ∷ ρ) (erase b) ≡ eval (eval σ e ∷ σ) b
    bind-runtime {ρ = ρ} {σ} {e} ub a same with eval ρ (erase e) | eval σ e
    bind-runtime ub a refl | v | .v = sound ub (runtime a)

  -- An environment with one value for each variable of the context.
  data Fits : Context → Env → Set where
    [] : Fits [] []
    _∷_ : ∀ {q Γ ρ} v → Fits Γ ρ → Fits (q ∷ Γ) (v ∷ ρ)

  reflexive : ∀ {Γ ρ} → Fits Γ ρ → Agree Γ ρ ρ
  reflexive [] = []
  reflexive {runtime ∷ _} (_ ∷ f) = runtime (reflexive f)
  reflexive {erased ∷ _} (_ ∷ f) = erased (reflexive f)

  -- Noninterference: changing only erased variables does not change the
  -- value of runtime code.
  noninterference : ∀ {Γ ρ σ e} → Uses run-time Γ e → Fits Γ ρ → Agree Γ ρ σ → eval ρ e ≡ eval σ e
  noninterference {ρ = ρ} {σ} {e} u f a = across (sound u (reflexive f)) (sound u a)
    where
      across : ∀ {x y z : ℕ} → x ≡ y → x ≡ z → y ≡ z
      across refl refl = refl

  data Empty : Set where

  -- let @0 x = 1 in x uses an erased variable at runtime. The check
  -- rejects it, and erasing it would change its value from 1 to 0.
  leak : Expr
  leak = bind erased (lit 1) (var zero)

  leak-rejected : Uses run-time [] leak → Empty
  leak-rejected (bind _ ())

  leak-value : eval [] leak ≡ 1
  leak-value = refl

  leak-erased : eval [] (erase leak) ≡ 0
  leak-erased = refl

  -- let @0 x = 1 in (2 : x): the erased variable may appear in a type.
  typed : Uses run-time [] (bind erased (lit 1) (annotate (lit 2) (var zero)))
  typed = bind lit (annotate lit here-erased)

  -- Under an erased binder, the bound value may use erased variables.
  resurrected : Uses run-time (erased ∷ []) (bind erased (succ (var zero)) (lit 0))
  resurrected = bind (succ here-erased) lit
