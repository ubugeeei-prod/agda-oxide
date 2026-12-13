{-# OPTIONS --safe --without-K #-}

module quotation where

open import Agda.Builtin.Nat using (zero; suc; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

module ReflectedFixity where
  open import Agda.Builtin.Reflection
    using (Name; primQNameFixity; fixity; left-assoc; right-assoc; non-assoc;
           related; unrelated)

  module Original where
    infixr 5 _⊖_
    _⊖_ : Set → Set → Set
    x ⊖ y = y

  open Original using () renaming (_⊖_ to infixl 8.5 _⊘_)
  module Copy = Original

  same-name : quote Original._⊖_ ≡ quote _⊘_
  same-name = refl

  renamed : primQNameFixity (quote _⊘_) ≡ fixity left-assoc (related 8.5)
  renamed = refl

  copied : primQNameFixity (quote Copy._⊖_) ≡ fixity right-assoc (related 5.0)
  copied = refl

  plain : primQNameFixity (quote Name) ≡ fixity non-assoc unrelated
  plain = refl

-- quoteTerm eta-contracts lambdas before it reflects a term: λ x → f x is
-- f when f does not use x, and f then loses the binder of x. This file
-- models the contraction on de Bruijn terms, as quotation.ml's [occurs],
-- [lower], and [eta_contract] do, and proves that it gives back the
-- function of an eta-expansion.

data Term : Set where
  var : ℕ → Term
  app : Term → Term → Term
  lam : Term → Term

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else _ = x
if false then _ else y = y

_==_ : ℕ → ℕ → Bool
zero == zero = true
zero == suc _ = false
suc _ == zero = false
suc m == suc n = m == n

pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

-- Whether index d occurs.
occurs : ℕ → Term → Bool
occurs d (var n) = d == n
occurs d (app f a) = occurs d f ∨ occurs d a
occurs d (lam t) = occurs (suc d) t

-- Remove binder d, which does not occur.
lower : ℕ → Term → Term
lower d (var n) = if d < n then var (pred n) else var n
lower d (app f a) = app (lower d f) (lower d a)
lower d (lam t) = lam (lower (suc d) t)

-- Add binder d.
weaken : ℕ → Term → Term
weaken d (var n) = if n < d then var n else var (suc n)
weaken d (app f a) = app (weaken d f) (weaken d a)
weaken d (lam t) = lam (weaken (suc d) t)

-- One contraction at the root, after the body is contracted.
contract : Term → Term
contract (lam (app f (var zero))) =
  if occurs zero f then lam (app f (var zero)) else lower zero f
contract t = t

-- Arithmetic facts about the builtin comparison.
<-irrefl : ∀ n → (n < n) ≡ false
<-irrefl zero = refl
<-irrefl (suc n) = <-irrefl n

<-suc : ∀ d n → (n < d) ≡ false → (d < suc n) ≡ true
<-suc zero n p = refl
<-suc (suc d) zero ()
<-suc (suc d) (suc n) p = <-suc d n p

<-false : ∀ d n → (n < d) ≡ true → (d < n) ≡ false
<-false zero n ()
<-false (suc d) zero p = refl
<-false (suc d) (suc n) p = <-false d n p

==-false : ∀ d n → (n < d) ≡ true → (d == n) ≡ false
==-false zero n ()
==-false (suc d) zero p = refl
==-false (suc d) (suc n) p = ==-false d n p

==-suc : ∀ d n → (n < d) ≡ false → (d == suc n) ≡ false
==-suc zero n p = refl
==-suc (suc d) zero ()
==-suc (suc d) (suc n) p = ==-suc d n p

-- Lowering undoes weakening at the same binder.
lower-weaken : ∀ d t → lower d (weaken d t) ≡ t
lower-weaken d (var n) with n < d in below
... | true rewrite <-false d n below = refl
... | false rewrite <-suc d n below = refl
lower-weaken d (app f a) rewrite lower-weaken d f | lower-weaken d a = refl
lower-weaken d (lam t) rewrite lower-weaken (suc d) t = refl

-- A weakened term does not use the binder that weakening added.
fresh : ∀ d t → occurs d (weaken d t) ≡ false
fresh d (var n) with n < d in below
... | true = ==-false d n below
... | false = ==-suc d n below
fresh d (app f a) rewrite fresh d f | fresh d a = refl
fresh d (lam t) = fresh (suc d) t

-- Contracting the eta-expansion of f gives f back.
contract-eta : ∀ f → contract (lam (app (weaken zero f) (var zero))) ≡ f
contract-eta f rewrite fresh zero f = lower-weaken zero f

-- A lambda whose body uses its variable elsewhere stays.
kept : contract (lam (app (var zero) (var zero))) ≡ lam (app (var zero) (var zero))
kept = refl

-- Reflecting a whole term contracts every lambda from the inside out, as
-- [eta_contract] does on the way up. Unquoting embeds a reflected term
-- back into the core syntax unchanged, so quoting after unquoting is the
-- identity exactly on the terms that reflection returns. That is the
-- idempotence of reflect.
reflect : Term → Term
reflect (var n) = var n
reflect (app f a) = app (reflect f) (reflect a)
reflect (lam t) = contract (lam (reflect t))

data ⊥ : Set where

-- A lambda body that contraction keeps: when it applies some f to the
-- bound variable, f uses that variable.
Kept : Term → Set
Kept b = ∀ f → b ≡ app f (var zero) → occurs zero f ≡ true

-- Terms in which every lambda is kept.
data Short : Term → Set where
  var : ∀ n → Short (var n)
  app : ∀ {f a} → Short f → Short a → Short (app f a)
  lam : ∀ {b} → Short b → Kept b → Short (lam b)

contract-kept : ∀ b → Kept b → contract (lam b) ≡ lam b
contract-kept (var n) _ = refl
contract-kept (lam t) _ = refl
contract-kept (app f (var zero)) k rewrite k f refl = refl
contract-kept (app f (var (suc n))) _ = refl
contract-kept (app f (app g h)) _ = refl
contract-kept (app f (lam t)) _ = refl

-- Reflection fixes a short term.
short-fixed : ∀ {t} → Short t → reflect t ≡ t
short-fixed (var n) = refl
short-fixed (app sf sa) rewrite short-fixed sf | short-fixed sa = refl
short-fixed (lam {b} sb k) rewrite short-fixed sb = contract-kept b k

-- Order facts for lowering.
lt-neq : ∀ e n → (e < n) ≡ true → (e == n) ≡ false
lt-neq zero zero ()
lt-neq zero (suc n) _ = refl
lt-neq (suc e) zero ()
lt-neq (suc e) (suc n) p = lt-neq e n p

lt-step : ∀ e d n → (e < d) ≡ true → (d < n) ≡ true → (suc e < n) ≡ true
lt-step zero (suc d) (suc zero) _ ()
lt-step zero (suc d) (suc (suc n)) _ _ = refl
lt-step (suc e) (suc d) (suc n) p q = lt-step e d n p q
lt-step zero zero _ () _
lt-step (suc e) zero _ () _
lt-step _ (suc d) zero _ ()

weaken-lt : ∀ e n → (suc e < n) ≡ true → (e < n) ≡ true
weaken-lt e zero ()
weaken-lt zero (suc n) _ = refl
weaken-lt (suc e) (suc n) p = weaken-lt e n p

lt-trans : ∀ e d n → (e < d) ≡ true → (d < n) ≡ true → (e < n) ≡ true
lt-trans e d n p q = weaken-lt e n (lt-step e d n p q)

pred-neq : ∀ e n → (suc e < n) ≡ true → (e == pred n) ≡ false
pred-neq e zero ()
pred-neq e (suc n) p = lt-neq e n p

-- Lowering a binder above e keeps the occurrences of e.
occurs-lower : ∀ e d t → (e < d) ≡ true → occurs e (lower d t) ≡ occurs e t
occurs-lower e d (var n) ed with d < n in dn
... | true rewrite pred-neq e n (lt-step e d n ed dn) | lt-neq e n (lt-trans e d n ed dn) = refl
... | false = refl
occurs-lower e d (app f a) ed rewrite occurs-lower e d f ed | occurs-lower e d a ed = refl
occurs-lower e d (lam t) ed = occurs-lower (suc e) (suc d) t ed

-- Lowering a binder outside a kept body keeps it.
kept-lower : ∀ d b → Kept b → Kept (lower (suc d) b)
kept-lower d (var n) _ g e with suc d < n
kept-lower d (var n) _ g () | true
kept-lower d (var n) _ g () | false
kept-lower d (lam t) _ g ()
kept-lower d (app f (var zero)) k .(lower (suc d) f) refl =
  occurs-lower zero (suc d) f refl ⟨ k f refl ⟩
  where
    _⟨_⟩ : ∀ {a b : Bool} → a ≡ b → b ≡ true → a ≡ true
    refl ⟨ p ⟩ = p
kept-lower d (app f (var (suc zero))) _ g ()
kept-lower d (app f (var (suc (suc n)))) _ g e with d < suc n
kept-lower d (app f (var (suc (suc n)))) _ g () | true
kept-lower d (app f (var (suc (suc n)))) _ g () | false
kept-lower d (app f (app _ _)) _ g ()
kept-lower d (app f (lam _)) _ g ()

short-if : ∀ c {x y} → Short x → Short y → Short (if c then x else y)
short-if true sx _ = sx
short-if false _ sy = sy

lower-short : ∀ d {t} → Short t → Short (lower d t)
lower-short d (var n) = short-if (d < n) (var (pred n)) (var n)
lower-short d (app sf sa) = app (lower-short d sf) (lower-short d sa)
lower-short d (lam {b} sb k) = lam (lower-short (suc d) sb) (kept-lower d b k)

-- Contracting a lambda with a short body gives a short term.
contract-short : ∀ b → Short b → Short (contract (lam b))
contract-short (var n) s = lam s (λ f ())
contract-short (lam t) s = lam s (λ f ())
contract-short (app f (var zero)) s with occurs zero f in used
contract-short (app f (var zero)) s | true = lam s (λ { g refl → used })
contract-short (app f (var zero)) (app sf _) | false = lower-short zero sf
contract-short (app f (var (suc n))) s = lam s (λ g ())
contract-short (app f (app g h)) s = lam s (λ g′ ())
contract-short (app f (lam t)) s = lam s (λ g ())

reflect-short : ∀ t → Short (reflect t)
reflect-short (var n) = var n
reflect-short (app f a) = app (reflect-short f) (reflect-short a)
reflect-short (lam t) = contract-short (reflect t) (reflect-short t)

-- Quoting the unquoted reflection of a term gives the same reflection.
reflect-idempotent : ∀ t → reflect (reflect t) ≡ reflect t
reflect-idempotent t = short-fixed (reflect-short t)
