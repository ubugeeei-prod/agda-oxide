module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

variable m n k : Nat

data Fin : Nat → Set where
  zero : Fin (suc n)
  suc  : Fin n → Fin (suc n)

_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
just a  >>= f = f a
nothing >>= f = nothing
map : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
map f m = m >>= λ a → just (f a)

-- Types over m type variables, and simultaneous substitution.
infixr 5 _⇒_
data Ty (m : Nat) : Set where
  var : Fin m → Ty m
  nat : Ty m
  _⇒_ : Ty m → Ty m → Ty m

_◃_ : (Fin m → Ty n) → Ty m → Ty n
f ◃ var x   = f x
f ◃ nat     = nat
f ◃ (s ⇒ t) = (f ◃ s) ⇒ (f ◃ t)

-- Unification by structural recursion (McBride 2003). `thick x y` drops x.
thick : Fin (suc n) → Fin (suc n) → Maybe (Fin n)
thick zero    zero            = nothing
thick zero    (suc y)         = just y
thick {suc n} (suc x) zero    = just zero
thick {suc n} (suc x) (suc y) = map suc (thick x y)

-- The occurs check: t without x, if x does not occur in t.
check : Fin (suc n) → Ty (suc n) → Maybe (Ty n)
check x (var y) = map var (thick x y)
check x nat     = just nat
check x (s ⇒ t) = check x s >>= λ s′ → map (s′ ⇒_) (check x t)

_for_ : Ty n → Fin (suc n) → Fin (suc n) → Ty n
(t for x) y with thick x y
... | just y′ = var y′
... | nothing = t

-- A solution eliminates one variable per step, so each step lowers m:
-- that, and the size of the types, is why `amgu` terminates.
data AList : Nat → Nat → Set where
  anil      : AList n n
  _asnoc_/_ : AList m n → Ty m → Fin (suc m) → AList (suc m) n

sub : AList m n → Fin m → Ty n
sub anil              = var
sub (σ asnoc t / x) y = sub σ ◃ (t for x) y

amgu : Ty m → Ty m → Σ Nat (AList m) → Maybe (Σ Nat (AList m))
amgu nat       nat       acc = just acc
amgu nat       (_ ⇒ _)   acc = nothing
amgu (_ ⇒ _)   nat       acc = nothing
amgu (s₁ ⇒ s₂) (t₁ ⇒ t₂) acc = amgu s₁ t₁ acc >>= amgu s₂ t₂
amgu {suc m} (var x) (var y) (_ , anil) with thick x y
... | just y′ = just (m , (anil asnoc var y′ / x))
... | nothing = just (suc m , anil)
amgu {suc m} (var x) t (_ , anil) = map (λ t′ → m , (anil asnoc t′ / x)) (check x t)
amgu {suc m} s (var y) (_ , anil) = map (λ s′ → m , (anil asnoc s′ / y)) (check y s)
amgu {suc m} s t (n , (σ asnoc r / z)) =
  map (λ { (k , ρ) → k , (ρ asnoc r / z) }) (amgu ((r for z) ◃ s) ((r for z) ◃ t) (n , σ))

-- Equality of types, with evidence when it holds.
_≟_ : (s t : Ty n) → Maybe (s ≡ t)
var zero    ≟ var zero    = just refl
var (suc x) ≟ var (suc y) = (var x ≟ var y) >>= λ { refl → just refl }
nat         ≟ nat         = just refl
(s₁ ⇒ s₂)   ≟ (t₁ ⇒ t₂)   = (s₁ ≟ t₁) >>= λ { refl → (s₂ ≟ t₂) >>= λ { refl → just refl } }
_           ≟ _           = nothing

-- A returned unifier carries a proof that it unifies s and t. (That it is
-- most general is not proved here.)
unify : (s t : Ty m) → Maybe (Σ Nat λ n → Σ (Fin m → Ty n) λ f → f ◃ s ≡ f ◃ t)
unify {m} s t = amgu s t (m , anil) >>= λ { (n , σ) →
  map (λ eq → n , sub σ , eq) ((sub σ ◃ s) ≟ (sub σ ◃ t)) }

-- A λ-calculus with let, in de Bruijn notation.
infixl 7 _·_
data Expr (n : Nat) : Set where
  var  : Fin n → Expr n
  lit  : Nat → Expr n
  ƛ_   : Expr (suc n) → Expr n
  _·_  : Expr n → Expr n → Expr n
  let′ : Expr n → Expr (suc n) → Expr n

-- Constraint generation threads a fresh-variable counter and equations.
Eqs : Nat → Set
Eqs M = List (Σ (Ty M) λ _ → Ty M)

Gen : Nat → Set
Gen M = Nat → Eqs M → Maybe (Σ Nat λ _ → Σ (Ty M) λ _ → Eqs M)

-- A λ-bound variable has one type. A let-bound one keeps the generator of
-- its definition and each use reruns it with fresh variables: polymorphism
-- by let-expansion, which types the same terms as Hindley–Milner.
data Entry (M : Nat) : Set where
  mono : Ty M → Entry M
  poly : Gen M → Entry M

fresh : Nat → Maybe (Fin m)
fresh {zero}  _       = nothing
fresh {suc m} zero    = just zero
fresh {suc m} (suc c) = map suc (fresh c)

_,,_ : ∀ {A : Set} → (Fin n → A) → A → Fin (suc n) → A
(Γ ,, b) zero    = b
(Γ ,, b) (suc i) = Γ i

infer : ∀ {M} → (Fin n → Entry M) → Expr n → Gen M
infer Γ (var i) c E with Γ i
... | mono τ = just (c , τ , E)
... | poly g = g c E
infer Γ (lit _) c E = just (c , nat , E)
infer Γ (ƛ e) c E = fresh c >>= λ α → infer (Γ ,, mono (var α)) e (suc c) E
  >>= λ { (c′ , τ , E′) → just (c′ , var α ⇒ τ , E′) }
infer Γ (f · a) c E = infer Γ f c E >>= λ { (c₁ , φ , E₁) → infer Γ a c₁ E₁
  >>= λ { (c₂ , α , E₂) → fresh c₂ >>= λ β → just (suc c₂ , var β , ((φ , α ⇒ var β) ∷ E₂)) } }
infer Γ (let′ e₁ e₂) c E = infer Γ e₁ c E >>= λ { (c₁ , _ , E₁) →
  infer (Γ ,, poly (infer Γ e₁)) e₂ c₁ E₁ }

-- All equations form one unification problem between two tuples.
pack : ∀ {M} → Eqs M → Σ (Ty M) λ _ → Ty M
pack []            = nat , nat
pack ((s , t) ∷ E) = (s ⇒ fst (pack E)) , (t ⇒ snd (pack E))

typeOf : (M : Nat) → Expr zero → Maybe (Σ Nat Ty)
typeOf M e = infer {M = M} (λ ()) e 0 [] >>= λ { (_ , τ , E) →
  unify (fst (pack E)) (snd (pack E)) >>= λ { (n , f , _) → just (n , f ◃ τ) } }

-- Declarative typing. A let-bound variable may take any type of its body.
data Ctx (k : Nat) : Nat → Set where
  ∅      : Ctx k zero
  _▸_    : Ctx k n → Ty k → Ctx k (suc n)
  _▸let_ : Ctx k n → Expr n → Ctx k (suc n)

data _⊢_∶_ {k} : Ctx k n → Expr n → Ty k → Set where
  here : ∀ {Γ : Ctx k n} {τ} → (Γ ▸ τ) ⊢ var zero ∶ τ
  inst : ∀ {Γ : Ctx k n} {e τ} → Γ ⊢ e ∶ τ → (Γ ▸let e) ⊢ var zero ∶ τ
  skip : ∀ {Γ : Ctx k n} {i τ σ} → Γ ⊢ var i ∶ τ → (Γ ▸ σ) ⊢ var (suc i) ∶ τ
  pass : ∀ {Γ : Ctx k n} {i τ e} → Γ ⊢ var i ∶ τ → (Γ ▸let e) ⊢ var (suc i) ∶ τ
  lit  : ∀ {Γ : Ctx k n} {x} → Γ ⊢ lit x ∶ nat
  abs  : ∀ {Γ : Ctx k n} {e σ τ} → (Γ ▸ σ) ⊢ e ∶ τ → Γ ⊢ ƛ e ∶ (σ ⇒ τ)
  app  : ∀ {Γ : Ctx k n} {f a σ τ} → Γ ⊢ f ∶ (σ ⇒ τ) → Γ ⊢ a ∶ σ → Γ ⊢ f · a ∶ τ
  bind : ∀ {Γ : Ctx k n} {e₁ e₂ σ τ} → Γ ⊢ e₁ ∶ σ → (Γ ▸let e₁) ⊢ e₂ ∶ τ → Γ ⊢ let′ e₁ e₂ ∶ τ

-- The identity is polymorphic when let-bound, and monomorphic when λ-bound.
id : Expr n
id = ƛ var zero

twice : Expr zero
twice = let′ id (var zero · var zero · lit 3)

polymorphic : typeOf 8 twice ≡ just (4 , nat)
polymorphic = refl

-- The inferred type is derivable: soundness for this example.
twice-typed : ∅ {k = 0} ⊢ twice ∶ nat
twice-typed = bind {σ = nat ⇒ nat} (abs here) (app (app (inst (abs here)) (inst (abs here))) lit)

monomorphic : typeOf 8 ((ƛ (var zero · var zero · lit 3)) · id) ≡ nothing
monomorphic = refl
