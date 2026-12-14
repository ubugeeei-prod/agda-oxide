module hindley_milner where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

variable m n k : Nat

------------------------------------------------------------------------
-- Logic, equality and arithmetic

data ⊥ : Set where

infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : zero ≤ n
  s≤s : m ≤ n → suc m ≤ suc n

≤-refl : n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

n≤m+n : ∀ m n → n ≤ m + n
n≤m+n zero    n = ≤-refl
n≤m+n (suc m) n = ≤-step (n≤m+n m n)

¬suc≤ : suc n ≤ n → ⊥
¬suc≤ (s≤s p) = ¬suc≤ p

data Fin : Nat → Set where
  zero : Fin (suc n)
  suc  : Fin n → Fin (suc n)

_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
just a  >>= f = f a
nothing >>= f = nothing

mapMaybe : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapMaybe f m = m >>= λ a → just (f a)

-- Inverting a successful bind.
bind-inv : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) {b} →
           (m >>= f) ≡ just b → Σ A λ a → (m ≡ just a) × (f a ≡ just b)
bind-inv (just a) f eq = a , refl , eq
bind-inv nothing  f ()

------------------------------------------------------------------------
-- Types over m type variables, and simultaneous substitution

infixr 5 _⇒_
data Ty (m : Nat) : Set where
  var : Fin m → Ty m
  nat : Ty m
  _⇒_ : Ty m → Ty m → Ty m

⇒-injˡ : ∀ {s₁ s₂ t₁ t₂ : Ty m} → s₁ ⇒ s₂ ≡ t₁ ⇒ t₂ → s₁ ≡ t₁
⇒-injˡ refl = refl

⇒-injʳ : ∀ {s₁ s₂ t₁ t₂ : Ty m} → s₁ ⇒ s₂ ≡ t₁ ⇒ t₂ → s₂ ≡ t₂
⇒-injʳ refl = refl

Subst : Nat → Nat → Set
Subst m n = Fin m → Ty n

infixr 6 _◃_
_◃_ : Subst m n → Ty m → Ty n
f ◃ var x   = f x
f ◃ nat     = nat
f ◃ (s ⇒ t) = (f ◃ s) ⇒ (f ◃ t)

-- Composition, and pointwise equality, of substitutions.
infixr 7 _⊙_
_⊙_ : Subst n k → Subst m n → Subst m k
(g ⊙ f) x = g ◃ f x

infix 4 _≈_
_≈_ : Subst m n → Subst m n → Set
f ≈ g = ∀ x → f x ≡ g x

◃-cong : {f g : Subst m n} → f ≈ g → ∀ t → f ◃ t ≡ g ◃ t
◃-cong e (var x) = e x
◃-cong e nat     = refl
◃-cong e (s ⇒ t) = cong₂ _⇒_ (◃-cong e s) (◃-cong e t)

◃-id : (t : Ty m) → var ◃ t ≡ t
◃-id (var x) = refl
◃-id nat     = refl
◃-id (s ⇒ t) = cong₂ _⇒_ (◃-id s) (◃-id t)

◃-assoc : (g : Subst n k) (f : Subst m n) (t : Ty m) → (g ⊙ f) ◃ t ≡ g ◃ (f ◃ t)
◃-assoc g f (var x) = refl
◃-assoc g f nat     = refl
◃-assoc g f (s ⇒ t) = cong₂ _⇒_ (◃-assoc g f s) (◃-assoc g f t)

------------------------------------------------------------------------
-- Unifiers and most general unifiers

Unifies : Ty m → Ty m → Subst m n → Set
Unifies s t f = f ◃ s ≡ f ◃ t

-- f unifies s and t, and every other unifier factors through f.
record MGU (s t : Ty m) (f : Subst m n) : Set where
  constructor mgu
  field
    unifies : Unifies s t f
    factors : ∀ {k} (g : Subst m k) → Unifies s t g → Σ (Subst n k) λ h → g ≈ h ⊙ f

open MGU using (unifies; factors)

MGU-≈ : {s t : Ty m} {f f′ : Subst m n} → f ≈ f′ → MGU s t f → MGU s t f′
MGU-≈ {s = s} {t} e (mgu u fs) =
  mgu (trans (sym (◃-cong e s)) (trans u (◃-cong e t)))
      λ g ug → let h , g≈ = fs g ug in h , λ x → trans (g≈ x) (cong (h ◃_) (e x))

MGU-sym : {s t : Ty m} {f : Subst m n} → MGU s t f → MGU t s f
MGU-sym (mgu u fs) = mgu (sym u) λ g ug → fs g (sym ug)

-- The identity unifies a type with itself, most generally.
MGU-refl : {t : Ty m} → MGU t t var
MGU-refl = mgu refl λ g _ → g , λ x → refl

-- Unifying s₁ ⇒ s₂ with t₁ ⇒ t₂: unify the domains, then the codomains
-- under that solution (McBride's optimist lemma).
private
  after : ∀ {s t : Ty m} {f : Subst m n} {h : Subst m k} {h₁ : Subst n k} →
          h ≈ h₁ ⊙ f → Unifies s t h → Unifies (f ◃ s) (f ◃ t) h₁
  after {s = s} {t} {f} {h} {h₁} h≈ u =
    trans (sym (◃-assoc h₁ f s))
          (trans (sym (◃-cong h≈ s)) (trans u (trans (◃-cong h≈ t) (◃-assoc h₁ f t))))

optimist : ∀ {s₁ s₂ t₁ t₂ : Ty m} {f : Subst m n} {g : Subst n k} →
           MGU s₁ t₁ f → MGU (f ◃ s₂) (f ◃ t₂) g → MGU (s₁ ⇒ s₂) (t₁ ⇒ t₂) (g ⊙ f)
optimist {s₁ = s₁} {s₂} {t₁} {t₂} {f} {g} (mgu u₁ fs₁) (mgu u₂ fs₂) =
  mgu (cong₂ _⇒_ (trans (◃-assoc g f s₁) (trans (cong (g ◃_) u₁) (sym (◃-assoc g f t₁))))
                 (trans (◃-assoc g f s₂) (trans u₂ (sym (◃-assoc g f t₂)))))
      λ h e → let h₁ , h≈  = fs₁ h (⇒-injˡ e)
                  h₂ , h₁≈ = fs₂ h₁ (after {s = s₂} {t₂} {f} h≈ (⇒-injʳ e))
              in h₂ , λ x → trans (h≈ x) (trans (◃-cong h₁≈ (f x)) (◃-assoc h₂ g (f x)))

-- If the codomains cannot be unified after the domains, nothing unifies.
pessimist : ∀ {s₁ s₂ t₁ t₂ : Ty m} {f : Subst m n} →
            MGU s₁ t₁ f → (∀ {k} (g : Subst n k) → Unifies (f ◃ s₂) (f ◃ t₂) g → ⊥) →
            ∀ {k} (h : Subst m k) → Unifies (s₁ ⇒ s₂) (t₁ ⇒ t₂) h → ⊥
pessimist {s₂ = s₂} {t₂ = t₂} {f = f} (mgu _ fs) ¬u h e =
  let h₁ , h≈ = fs h (⇒-injˡ e) in ¬u h₁ (after {s = s₂} {t₂} {f} h≈ (⇒-injʳ e))

------------------------------------------------------------------------
-- Removing one variable: thin and thick

-- thin x embeds Fin n into Fin (suc n), skipping x.
thin : Fin (suc n) → Fin n → Fin (suc n)
thin zero    y       = suc y
thin (suc x) zero    = zero
thin (suc x) (suc y) = suc (thin x y)

-- thick x y is the preimage of y under thin x, if y is not x.
thick : Fin (suc n) → Fin (suc n) → Maybe (Fin n)
thick zero    zero            = nothing
thick zero    (suc y)         = just y
thick {suc n} (suc x) zero    = just zero
thick {suc n} (suc x) (suc y) = mapMaybe suc (thick x y)

thick-self : (x : Fin (suc n)) → thick x x ≡ nothing
thick-self zero            = refl
thick-self {suc n} (suc x) = cong (mapMaybe suc) (thick-self x)

thick-thin : (x : Fin (suc n)) (y : Fin n) → thick x (thin x y) ≡ just y
thick-thin zero    y       = refl
thick-thin (suc x) zero    = refl
thick-thin (suc x) (suc y) = cong (mapMaybe suc) (thick-thin x y)

-- Every y is x itself or thin x y′ for some y′.
data Thick (x : Fin (suc n)) : Fin (suc n) → Set where
  same  : Thick x x
  other : ∀ y → Thick x (thin x y)

thick-view : (x y : Fin (suc n)) → Thick x y
thick-view zero    zero    = same
thick-view zero    (suc y) = other y
thick-view {suc n} (suc x) zero = other zero
thick-view {suc n} (suc x) (suc y) with thick-view x y
... | same     = same
... | other y′ = other (suc y′)

↑ : Fin (suc n) → Subst n (suc n)
↑ x y = var (thin x y)

-- (t for x) replaces x by t and renumbers the other variables.
fill : Ty n → Maybe (Fin n) → Ty n
fill t nothing  = t
fill t (just y) = var y

_for_ : Ty n → Fin (suc n) → Subst (suc n) n
(t for x) y = fill t (thick x y)

-- If x does not occur in ↑ x ◃ t, then (t for x) is its most general
-- solution with var x.
flex-mgu : (x : Fin (suc n)) (t : Ty n) → MGU (var x) (↑ x ◃ t) (t for x)
flex-mgu x t = mgu solves factor
  where
  solves : (t for x) x ≡ (t for x) ◃ (↑ x ◃ t)
  solves = trans (cong (fill t) (thick-self x))
                 (sym (trans (sym (◃-assoc (t for x) (↑ x) t))
                             (trans (◃-cong (λ y → cong (fill t) (thick-thin x y)) t) (◃-id t))))

  factor : ∀ {k} (g : Subst (suc _) k) → g x ≡ g ◃ (↑ x ◃ t) → Σ _ λ h → g ≈ h ⊙ (t for x)
  factor g u = (g ⊙ ↑ x) , λ y → pointwise y (thick-view x y)
    where
    pointwise : ∀ y → Thick x y → g y ≡ (g ⊙ ↑ x) ◃ fill t (thick x y)
    pointwise _ same =
      trans u (trans (sym (◃-assoc g (↑ x) t))
                     (cong (λ r → (g ⊙ ↑ x) ◃ fill t r) (sym (thick-self x))))
    pointwise _ (other y) = cong (λ r → (g ⊙ ↑ x) ◃ fill t r) (sym (thick-thin x y))

------------------------------------------------------------------------
-- The occurs check

infix 4 _∈_
data _∈_ (x : Fin m) : Ty m → Set where
  here  : x ∈ var x
  left  : ∀ {s t} → x ∈ s → x ∈ s ⇒ t
  right : ∀ {s t} → x ∈ t → x ∈ s ⇒ t

data Check (x : Fin (suc m)) (t : Ty (suc m)) : Set where
  free   : (t′ : Ty m) → t ≡ ↑ x ◃ t′ → Check x t
  occurs : x ∈ t → Check x t

check : (x : Fin (suc m)) (t : Ty (suc m)) → Check x t
check x (var y) = checkVar (thick-view x y)
  where
  checkVar : ∀ {y} → Thick x y → Check x (var y)
  checkVar same       = occurs here
  checkVar (other y′) = free (var y′) refl
check x nat = free nat refl
check x (s ⇒ t) with check x s | check x t
... | free s′ p | free t′ q = free (s′ ⇒ t′) (cong₂ _⇒_ p q)
... | occurs o  | _         = occurs (left o)
... | free _ _  | occurs o  = occurs (right o)

size : Ty m → Nat
size (var x) = 1
size nat     = 1
size (s ⇒ t) = suc (size s + size t)

∈-size : (g : Subst m k) {x : Fin m} {t : Ty m} → x ∈ t → size (g x) ≤ size (g ◃ t)
∈-size g here = ≤-refl
∈-size g {t = s ⇒ t} (left p)  = ≤-trans (∈-size g p) (≤-step (m≤m+n (size (g ◃ s)) _))
∈-size g {t = s ⇒ t} (right p) = ≤-trans (∈-size g p) (≤-step (n≤m+n (size (g ◃ s)) _))

-- No substitution equates a variable with a type properly containing it.
no-cycle : (g : Subst m k) {x : Fin m} {s t : Ty m} → x ∈ s ⇒ t → g x ≡ g ◃ (s ⇒ t) → ⊥
no-cycle g {s = s} {t} (left p) e =
  ¬suc≤ (≤-trans (subst (_≤ size (g ◃ s)) (cong size e) (∈-size g p)) (m≤m+n _ _))
no-cycle g {s = s} {t} (right p) e =
  ¬suc≤ (≤-trans (subst (_≤ size (g ◃ t)) (cong size e) (∈-size g p)) (n≤m+n (size (g ◃ s)) _))

------------------------------------------------------------------------
-- Unification by structural recursion (McBride 2003)
--
-- A solution is a list of eliminations; each one removes a variable, so
-- recursion on the substitution built so far lowers m. That, and the size
-- of the types, is why `amgu` terminates without fuel.

data AList : Nat → Nat → Set where
  anil      : AList n n
  _asnoc_/_ : AList m n → Ty m → Fin (suc m) → AList (suc m) n

sub : AList m n → Subst m n
sub anil              = var
sub (σ asnoc t / x)   = sub σ ⊙ (t for x)

_++_ : AList n k → AList m n → AList m k
ρ ++ anil            = ρ
ρ ++ (σ asnoc t / x) = (ρ ++ σ) asnoc t / x

sub-++ : (ρ : AList n k) (σ : AList m n) → sub (ρ ++ σ) ≈ sub ρ ⊙ sub σ
sub-++ ρ anil            x = refl
sub-++ ρ (σ asnoc t / z) x =
  trans (◃-cong (sub-++ ρ σ) ((t for z) x)) (◃-assoc (sub ρ) (sub σ) ((t for z) x))

-- The outcome is a most general unifier, or a proof that there is none.
data Unify (s t : Ty m) : Set where
  success : ∀ {n} (ρ : AList m n) → MGU s t (sub ρ) → Unify s t
  failure : (∀ {n} (g : Subst m n) → Unifies s t g → ⊥) → Unify s t

Unify-≡ : {s s′ t t′ : Ty m} → s ≡ s′ → t ≡ t′ → Unify s t → Unify s′ t′
Unify-≡ refl refl r = r

Unify-sym : {s t : Ty m} → Unify s t → Unify t s
Unify-sym (success ρ u) = success ρ (MGU-sym u)
Unify-sym (failure ¬u)  = failure λ g e → ¬u g (sym e)

-- A variable against any type.
flex : (x : Fin (suc m)) (t : Ty (suc m)) → Unify (var x) t
flex x t with check x t
... | free t′ refl =
  success (anil asnoc t′ / x) (MGU-≈ (λ y → sym (◃-id ((t′ for x) y))) (flex-mgu x t′))
... | occurs here      = success anil MGU-refl
... | occurs o@(left _)  = failure λ g e → no-cycle g o e
... | occurs o@(right _) = failure λ g e → no-cycle g o e

-- Unify s and t under the substitution accumulated so far.
amgu : (s t : Ty m) (acc : AList m n) → Unify (sub acc ◃ s) (sub acc ◃ t)
amgu nat       nat       acc = success anil MGU-refl
amgu nat       (_ ⇒ _)   acc = failure λ g ()
amgu (_ ⇒ _)   nat       acc = failure λ g ()
amgu (s₁ ⇒ s₂) (t₁ ⇒ t₂) acc with amgu s₁ t₁ acc
... | failure ¬u = failure λ g e → ¬u g (⇒-injˡ e)
... | success ρ₁ m₁ with Unify-≡ (conv s₂) (conv t₂) (amgu s₂ t₂ (ρ₁ ++ acc))
  where
  conv : ∀ r → sub (ρ₁ ++ acc) ◃ r ≡ sub ρ₁ ◃ (sub acc ◃ r)
  conv r = trans (◃-cong (sub-++ ρ₁ acc) r) (◃-assoc (sub ρ₁) (sub acc) r)
...   | failure ¬u    = failure (pessimist {s₂ = sub acc ◃ s₂} {t₂ = sub acc ◃ t₂} m₁ ¬u)
...   | success ρ₂ m₂ =
  success (ρ₂ ++ ρ₁) (MGU-≈ (λ x → sym (sub-++ ρ₂ ρ₁ x)) (optimist m₁ m₂))
amgu {zero}  (var ()) t        acc
amgu {zero}  nat      (var ()) acc
amgu {zero}  (_ ⇒ _)  (var ()) acc
amgu {suc m} (var x)  t        anil = Unify-≡ refl (sym (◃-id t)) (flex x t)
amgu {suc m} nat      (var y)  anil = Unify-sym (flex y nat)
amgu {suc m} (s ⇒ t)  (var y)  anil =
  Unify-≡ (sym (◃-id (s ⇒ t))) refl (Unify-sym (flex y (s ⇒ t)))
amgu {suc m} (var x)  t        (σ asnoc r / z) =
  Unify-≡ (sym (◃-assoc (sub σ) (r for z) (var x))) (sym (◃-assoc (sub σ) (r for z) t))
          (amgu ((r for z) ◃ var x) ((r for z) ◃ t) σ)
amgu {suc m} nat      (var y)  (σ asnoc r / z) =
  Unify-≡ refl (sym (◃-assoc (sub σ) (r for z) (var y)))
          (amgu nat ((r for z) ◃ var y) σ)
amgu {suc m} (s ⇒ t)  (var y)  (σ asnoc r / z) =
  Unify-≡ (sym (◃-assoc (sub σ) (r for z) (s ⇒ t))) (sym (◃-assoc (sub σ) (r for z) (var y)))
          (amgu ((r for z) ◃ (s ⇒ t)) ((r for z) ◃ var y) σ)

-- Unification is decided: a most general unifier, or none at all.
unify : (s t : Ty m) → Unify s t
unify s t = Unify-≡ (◃-id s) (◃-id t) (amgu s t anil)

------------------------------------------------------------------------
-- A λ-calculus with let, in de Bruijn notation

infixl 7 _·_
data Expr (n : Nat) : Set where
  var  : Fin n → Expr n
  lit  : Nat → Expr n
  ƛ_   : Expr (suc n) → Expr n
  _·_  : Expr n → Expr n → Expr n
  let′ : Expr n → Expr (suc n) → Expr n

-- Declarative typing. A let-bound variable may take any type its
-- definition has: let-polymorphism by re-typing the definition at each use,
-- which types the same programs as Hindley–Milner's type schemes.
data Ctx (k : Nat) : Nat → Set where
  ∅      : Ctx k zero
  _▸_    : Ctx k n → Ty k → Ctx k (suc n)
  _▸let_ : Ctx k n → Expr n → Ctx k (suc n)

infix 3 _⊢_∶_
data _⊢_∶_ {k} : Ctx k n → Expr n → Ty k → Set where
  here : ∀ {Γ : Ctx k n} {τ} → (Γ ▸ τ) ⊢ var zero ∶ τ
  inst : ∀ {Γ : Ctx k n} {e τ} → Γ ⊢ e ∶ τ → (Γ ▸let e) ⊢ var zero ∶ τ
  skip : ∀ {Γ : Ctx k n} {i τ σ} → Γ ⊢ var i ∶ τ → (Γ ▸ σ) ⊢ var (suc i) ∶ τ
  pass : ∀ {Γ : Ctx k n} {i τ e} → Γ ⊢ var i ∶ τ → (Γ ▸let e) ⊢ var (suc i) ∶ τ
  lit  : ∀ {Γ : Ctx k n} {x} → Γ ⊢ lit x ∶ nat
  abs  : ∀ {Γ : Ctx k n} {e σ τ} → (Γ ▸ σ) ⊢ e ∶ τ → Γ ⊢ ƛ e ∶ σ ⇒ τ
  app  : ∀ {Γ : Ctx k n} {f a σ τ} → Γ ⊢ f ∶ σ ⇒ τ → Γ ⊢ a ∶ σ → Γ ⊢ f · a ∶ τ
  bind : ∀ {Γ : Ctx k n} {e₁ e₂ σ τ} → Γ ⊢ e₁ ∶ σ → (Γ ▸let e₁) ⊢ e₂ ∶ τ →
         Γ ⊢ let′ e₁ e₂ ∶ τ

------------------------------------------------------------------------
-- Constraint generation
--
-- Inference threads a counter of fresh variables and a list of equations
-- over M type variables. A λ-bound variable has one type; a let-bound one
-- keeps the generator of its definition, and each use reruns it with
-- fresh variables.

Eqs : Nat → Set
Eqs M = List (Ty M × Ty M)

Gen : Nat → Set
Gen M = Nat → Eqs M → Maybe (Nat × Ty M × Eqs M)

data Entry (M : Nat) : Set where
  mono : Ty M → Entry M
  poly : Gen M → Entry M

gen : ∀ {M} → Entry M → Gen M
gen (mono τ) c E = just (c , τ , E)
gen (poly g) = g

fresh : Nat → Maybe (Fin m)
fresh {zero}  _       = nothing
fresh {suc m} zero    = just zero
fresh {suc m} (suc c) = mapMaybe suc (fresh c)

_,,_ : ∀ {A : Set} → (Fin n → A) → A → Fin (suc n) → A
(Γ ,, b) zero    = b
(Γ ,, b) (suc i) = Γ i

infer : ∀ {M} → (Fin n → Entry M) → Expr n → Gen M
absK  : ∀ {M} → (Fin n → Entry M) → Expr (suc n) → Nat → Eqs M → Fin M →
        Maybe (Nat × Ty M × Eqs M)
absK₂ : ∀ {M} → Fin M → Nat × Ty M × Eqs M → Maybe (Nat × Ty M × Eqs M)
appK₁ : ∀ {M} → (Fin n → Entry M) → Expr n → Nat × Ty M × Eqs M →
        Maybe (Nat × Ty M × Eqs M)
appK₂ : ∀ {M} → Ty M → Nat × Ty M × Eqs M → Maybe (Nat × Ty M × Eqs M)
appK₃ : ∀ {M} → Ty M → Ty M → Nat → Eqs M → Fin M → Maybe (Nat × Ty M × Eqs M)
letK  : ∀ {M} → (Fin n → Entry M) → Expr n → Expr (suc n) → Nat × Ty M × Eqs M →
        Maybe (Nat × Ty M × Eqs M)

infer Γ (var i)      c E = gen (Γ i) c E
infer Γ (lit _)      c E = just (c , nat , E)
infer Γ (ƛ e)        c E = fresh c >>= absK Γ e c E
infer Γ (f · a)      c E = infer Γ f c E >>= appK₁ Γ a
infer Γ (let′ e₁ e₂) c E = infer Γ e₁ c E >>= letK Γ e₁ e₂

absK Γ e c E α = infer (Γ ,, mono (var α)) e (suc c) E >>= absK₂ α
absK₂ α (c′ , τ , E′) = just (c′ , var α ⇒ τ , E′)
appK₁ Γ a (c₁ , φ , E₁) = infer Γ a c₁ E₁ >>= appK₂ φ
appK₂ φ (c₂ , α , E₂) = fresh c₂ >>= appK₃ φ α c₂ E₂
appK₃ φ α c₂ E₂ β = just (suc c₂ , var β , ((φ , α ⇒ var β) ∷ E₂))
letK Γ e₁ e₂ (c₁ , _ , E₁) = infer (Γ ,, poly (infer Γ e₁)) e₂ c₁ E₁

------------------------------------------------------------------------
-- Soundness of constraint generation, for every expression
--
-- Under any substitution f that solves the final equations, the type
-- produced is derivable. An environment is sound when every run of each
-- entry's generator yields a derivable type for that variable.

Solves : ∀ {M} → Subst M k → Eqs M → Set
Solves f []            = ⊤
Solves f ((s , t) ∷ E) = (f ◃ s ≡ f ◃ t) × Solves f E

Sound : ∀ {M} → Subst M k → (Fin n → Entry M) → Ctx k n → Set
Sound {n = n} {M = M} f Γ Δ =
  ∀ (i : Fin n) {c : Nat} {E : Eqs M} {c′ τ E′} →
  gen (Γ i) c E ≡ just (c′ , τ , E′) → Solves f E′ → (Δ ⊢ var i ∶ f ◃ τ) × Solves f E

sound-∅ : ∀ {M} (f : Subst M k) → Sound f (λ ()) ∅
sound-∅ f ()

sound-mono : ∀ {M} {Γ : Fin n → Entry M} {Δ : Ctx k n} (f : Subst M k) →
             Sound f Γ Δ → ∀ σ → Sound f (Γ ,, mono σ) (Δ ▸ (f ◃ σ))
sound-mono f S σ zero    refl sol = here , sol
sound-mono f S σ (suc i) eq   sol = let d , sol′ = S i eq sol in skip d , sol′

sound-poly : ∀ {M} {Γ : Fin n → Entry M} {Δ : Ctx k n} (f : Subst M k) {e₁} →
             Sound f Γ Δ →
             (∀ {c E c′ τ E′} → infer Γ e₁ c E ≡ just (c′ , τ , E′) → Solves f E′ →
              (Δ ⊢ e₁ ∶ f ◃ τ) × Solves f E) →
             Sound f (Γ ,, poly (infer Γ e₁)) (Δ ▸let e₁)
sound-poly f S H zero    eq sol = let d , sol′ = H eq sol in inst d , sol′
sound-poly f S H (suc i) eq sol = let d , sol′ = S i eq sol in pass d , sol′

sound : ∀ {M} {Γ : Fin n → Entry M} {Δ : Ctx k n} (f : Subst M k) → Sound f Γ Δ →
        ∀ e {c E c′ τ E′} → infer Γ e c E ≡ just (c′ , τ , E′) → Solves f E′ →
        (Δ ⊢ e ∶ f ◃ τ) × Solves f E
sound f S (var i) eq sol = S i eq sol
sound f S (lit x) refl sol = lit , sol
sound {Γ = Γ} f S (ƛ e) {c} {E} eq sol
  with bind-inv (fresh c) (absK Γ e c E) eq
... | α , _ , eq₁ with bind-inv (infer (Γ ,, mono (var α)) e (suc c) E) (absK₂ α) eq₁
...   | (c₁ , τ₁ , E₁) , eq₂ , refl with sound f (sound-mono f S (var α)) e eq₂ sol
...     | d , sol′ = abs d , sol′
sound {Γ = Γ} f S (fn · a) {c} {E} eq sol
  with bind-inv (infer Γ fn c E) (appK₁ Γ a) eq
... | (c₁ , φ , E₁) , eq₁ , eq₂ with bind-inv (infer Γ a c₁ E₁) (appK₂ φ) eq₂
...   | (c₂ , α , E₂) , eq₃ , eq₄ with bind-inv (fresh c₂) (appK₃ φ α c₂ E₂) eq₄
...     | β , _ , refl with sol
...       | e₀ , sol₂ with sound f S a eq₃ sol₂
...         | da , sol₁ with sound f S fn eq₁ sol₁
...           | df , sol₀ = app (subst (λ T → _ ⊢ fn ∶ T) e₀ df) da , sol₀
sound {Γ = Γ} f S (let′ e₁ e₂) {c} {E} eq sol
  with bind-inv (infer Γ e₁ c E) (letK Γ e₁ e₂) eq
... | (c₁ , τ₁ , E₁) , eq₁ , eq₂
  with sound f (sound-poly f S (λ eq′ sol′ → sound f S e₁ eq′ sol′)) e₂ eq₂ sol
...   | d₂ , sol₁ with sound f S e₁ eq₁ sol₁
...     | d₁ , sol₀ = bind d₁ d₂ , sol₀

------------------------------------------------------------------------
-- Type inference for closed programs

-- All equations, as one unification problem between two tuples.
pack : ∀ {M} → Eqs M → Ty M × Ty M
pack []            = nat , nat
pack ((s , t) ∷ E) = (s ⇒ fst (pack E)) , (t ⇒ snd (pack E))

pack-solves : ∀ {M} (E : Eqs M) (f : Subst M k) →
              Unifies (fst (pack E)) (snd (pack E)) f → Solves f E
pack-solves []            f u = tt
pack-solves ((s , t) ∷ E) f u = ⇒-injˡ u , pack-solves E f (⇒-injʳ u)

solves-pack : ∀ {M} (E : Eqs M) (f : Subst M k) →
              Solves f E → Unifies (fst (pack E)) (snd (pack E)) f
solves-pack []            f tt        = refl
solves-pack ((s , t) ∷ E) f (e , sol) = cong₂ _⇒_ e (solves-pack E f sol)

record Typing (e : Expr zero) : Set where
  constructor typing
  field
    vars       : Nat
    type       : Ty vars
    derivation : ∅ ⊢ e ∶ type

-- Every reported type comes with a derivation: inference is sound.
infer-closed : (M : Nat) (e : Expr zero) → Maybe (Typing e)
infer-closed M e = go (infer {M = M} (λ ()) e 0 []) refl
  where
  go : (r : Maybe (Nat × Ty M × Eqs M)) → infer (λ ()) e 0 [] ≡ r → Maybe (Typing e)
  go nothing _ = nothing
  go (just (c , τ , E)) eq with unify (fst (pack E)) (snd (pack E))
  ... | failure _   = nothing
  ... | success ρ u =
    just (typing _ (sub ρ ◃ τ)
                 (fst (sound (sub ρ) (sound-∅ (sub ρ)) e eq
                             (pack-solves E (sub ρ) (unifies u)))))

-- The reported type is the most general one the constraints allow: every
-- other solution g of the generated equations gives an instance of it.
-- (Completeness of constraint generation with respect to the declarative
-- rules, and hence principality among all derivations, is not proved.)
most-general : ∀ {M} {τ : Ty M} {E : Eqs M} {ρ : AList M n} →
               MGU (fst (pack E)) (snd (pack E)) (sub ρ) →
               ∀ {k} (g : Subst M k) → Solves g E →
               Σ (Subst n k) λ h → g ◃ τ ≡ h ◃ (sub ρ ◃ τ)
most-general {τ = τ} {E} {ρ} u g sol =
  let h , g≈ = factors u g (solves-pack E g sol)
  in h , trans (◃-cong g≈ τ) (◃-assoc h (sub ρ) τ)

typeOf : (M : Nat) → Expr zero → Maybe (Σ Nat Ty)
typeOf M e = mapMaybe (λ t → Typing.vars t , Typing.type t) (infer-closed M e)

------------------------------------------------------------------------
-- Examples

id : Expr n
id = ƛ var zero

-- The identity is polymorphic when let-bound ...
twice : Expr zero
twice = let′ id (var zero · var zero · lit 3)

polymorphic : typeOf 8 twice ≡ just (4 , nat)
polymorphic = refl

-- ... and monomorphic when λ-bound.
monomorphic : typeOf 8 ((ƛ (var zero · var zero · lit 3)) · id) ≡ nothing
monomorphic = refl

-- Principal types of combinators: α → α and α → β → α.
identity-type : typeOf 2 id ≡ just (2 , (var zero ⇒ var zero))
identity-type = refl

const-type : typeOf 2 (ƛ ƛ var (suc zero)) ≡ just (2 , (var zero ⇒ var (suc zero) ⇒ var zero))
const-type = refl

-- Self-application fails the occurs check.
self : typeOf 4 (ƛ (var zero · var zero)) ≡ nothing
self = refl
