module type_theory where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Logic

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Types, with decidable equality

infixr 7 _⇒_
infixr 8 _⊗_ _⊕_

data Ty : Set where
  bool        : Ty
  _⇒_ _⊗_ _⊕_ : Ty → Ty → Ty

module _ {A B C D : Ty} where
  ⇒-injˡ : A ⇒ B ≡ C ⇒ D → A ≡ C
  ⇒-injˡ refl = refl
  ⇒-injʳ : A ⇒ B ≡ C ⇒ D → B ≡ D
  ⇒-injʳ refl = refl
  ⊗-injˡ : A ⊗ B ≡ C ⊗ D → A ≡ C
  ⊗-injˡ refl = refl
  ⊗-injʳ : A ⊗ B ≡ C ⊗ D → B ≡ D
  ⊗-injʳ refl = refl
  ⊕-injˡ : A ⊕ B ≡ C ⊕ D → A ≡ C
  ⊕-injˡ refl = refl
  ⊕-injʳ : A ⊕ B ≡ C ⊕ D → B ≡ D
  ⊕-injʳ refl = refl

-- Two binary constructors are equal exactly when their arguments are.
dec₂ : ∀ (f : Ty → Ty → Ty) {A B C D} →
       (f A B ≡ f C D → A ≡ C) → (f A B ≡ f C D → B ≡ D) →
       Dec (A ≡ C) → Dec (B ≡ D) → Dec (f A B ≡ f C D)
dec₂ f l r (yes refl) (yes refl) = yes refl
dec₂ f l r (no ¬p)    _          = no λ e → ¬p (l e)
dec₂ f l r (yes _)    (no ¬q)    = no λ e → ¬q (r e)

_≟_ : (A B : Ty) → Dec (A ≡ B)
bool    ≟ bool    = yes refl
(A ⇒ B) ≟ (C ⇒ D) = dec₂ _⇒_ ⇒-injˡ ⇒-injʳ (A ≟ C) (B ≟ D)
(A ⊗ B) ≟ (C ⊗ D) = dec₂ _⊗_ ⊗-injˡ ⊗-injʳ (A ≟ C) (B ≟ D)
(A ⊕ B) ≟ (C ⊕ D) = dec₂ _⊕_ ⊕-injˡ ⊕-injʳ (A ≟ C) (B ≟ D)
bool    ≟ (_ ⇒ _) = no λ ()
bool    ≟ (_ ⊗ _) = no λ ()
bool    ≟ (_ ⊕ _) = no λ ()
(_ ⇒ _) ≟ bool    = no λ ()
(_ ⇒ _) ≟ (_ ⊗ _) = no λ ()
(_ ⇒ _) ≟ (_ ⊕ _) = no λ ()
(_ ⊗ _) ≟ bool    = no λ ()
(_ ⊗ _) ≟ (_ ⇒ _) = no λ ()
(_ ⊗ _) ≟ (_ ⊕ _) = no λ ()
(_ ⊕ _) ≟ bool    = no λ ()
(_ ⊕ _) ≟ (_ ⇒ _) = no λ ()
(_ ⊕ _) ≟ (_ ⊗ _) = no λ ()

------------------------------------------------------------------------
-- Raw terms (de Bruijn indices) and the typing relation
--
-- λ and the injections carry type annotations, so every typable term has
-- exactly one type and inference needs no unification.

data Term : Set where
  var        : Nat → Term
  lam        : Ty → Term → Term
  _·_        : Term → Term → Term
  true false : Term
  if_then_else_ : Term → Term → Term → Term
  ⟨_,_⟩      : Term → Term → Term
  π₁ π₂      : Term → Term
  inl inr    : Ty → Term → Term   -- inl B t : A ⊕ B, inr A t : A ⊕ B
  case_of_∣_ : Term → Term → Term → Term  -- both branches bind var 0

infixl 7 _·_

infixl 4 _▸_
data Ctx : Set where
  ∅   : Ctx
  _▸_ : Ctx → Ty → Ctx

infix 3 _∋_∶_ _⊢_∶_

data _∋_∶_ : Ctx → Nat → Ty → Set where
  Z : ∀ {Γ A} → Γ ▸ A ∋ zero ∶ A
  S : ∀ {Γ x A B} → Γ ∋ x ∶ A → Γ ▸ B ∋ suc x ∶ A

data _⊢_∶_ (Γ : Ctx) : Term → Ty → Set where
  ⊢var  : ∀ {x A} → Γ ∋ x ∶ A → Γ ⊢ var x ∶ A
  ⊢lam  : ∀ {t A B} → Γ ▸ A ⊢ t ∶ B → Γ ⊢ lam A t ∶ A ⇒ B
  ⊢app  : ∀ {t u A B} → Γ ⊢ t ∶ A ⇒ B → Γ ⊢ u ∶ A → Γ ⊢ t · u ∶ B
  ⊢true  : Γ ⊢ true ∶ bool
  ⊢false : Γ ⊢ false ∶ bool
  ⊢if   : ∀ {c a b A} → Γ ⊢ c ∶ bool → Γ ⊢ a ∶ A → Γ ⊢ b ∶ A →
          Γ ⊢ if c then a else b ∶ A
  ⊢pair : ∀ {a b A B} → Γ ⊢ a ∶ A → Γ ⊢ b ∶ B → Γ ⊢ ⟨ a , b ⟩ ∶ A ⊗ B
  ⊢fst  : ∀ {t A B} → Γ ⊢ t ∶ A ⊗ B → Γ ⊢ π₁ t ∶ A
  ⊢snd  : ∀ {t A B} → Γ ⊢ t ∶ A ⊗ B → Γ ⊢ π₂ t ∶ B
  ⊢inl  : ∀ {t A B} → Γ ⊢ t ∶ A → Γ ⊢ inl B t ∶ A ⊕ B
  ⊢inr  : ∀ {t A B} → Γ ⊢ t ∶ B → Γ ⊢ inr A t ∶ A ⊕ B
  ⊢case : ∀ {t l r A B C} → Γ ⊢ t ∶ A ⊕ B → Γ ▸ A ⊢ l ∶ C → Γ ▸ B ⊢ r ∶ C →
          Γ ⊢ case t of l ∣ r ∶ C

------------------------------------------------------------------------
-- Uniqueness of types

∋-unique : ∀ {Γ x A B} → Γ ∋ x ∶ A → Γ ∋ x ∶ B → A ≡ B
∋-unique Z     Z     = refl
∋-unique (S p) (S q) = ∋-unique p q

unique : ∀ {Γ t A B} → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → A ≡ B
unique (⊢var p)     (⊢var q)      = ∋-unique p q
unique (⊢lam d)     (⊢lam e)      = cong (_ ⇒_) (unique d e)
unique (⊢app d _)   (⊢app e _)    = ⇒-injʳ (unique d e)
unique ⊢true        ⊢true         = refl
unique ⊢false       ⊢false        = refl
unique (⊢if _ a _)  (⊢if _ b _)   = unique a b
unique (⊢pair a b)  (⊢pair c d)   = cong₂ _⊗_ (unique a c) (unique b d)
unique (⊢fst d)     (⊢fst e)      = ⊗-injˡ (unique d e)
unique (⊢snd d)     (⊢snd e)      = ⊗-injʳ (unique d e)
unique (⊢inl d)     (⊢inl e)      = cong (_⊕ _) (unique d e)
unique (⊢inr d)     (⊢inr e)      = cong (_ ⊕_) (unique d e)
unique (⊢case d l _) (⊢case e m _) with unique d e
... | refl = unique l m

-- The branches of a case have the scrutinee's summands in scope.
inv-case : ∀ {Γ t l r A B C} → Γ ⊢ t ∶ A ⊕ B → Γ ⊢ case t of l ∣ r ∶ C →
           Σ (Γ ▸ A ⊢ l ∶ C) (λ _ → Γ ▸ B ⊢ r ∶ C)
inv-case d (⊢case e l r) with unique d e
... | refl = l , r

------------------------------------------------------------------------
-- Type inference: sound and complete
--
-- `infer` returns a derivation, or a proof that none exists, so it
-- decides typability: soundness and completeness are part of its type.

Typable : Ctx → Term → Set
Typable Γ t = Σ Ty (λ A → Γ ⊢ t ∶ A)

lookup : ∀ Γ x → Dec (Σ Ty (λ A → Γ ∋ x ∶ A))
lookup ∅       x       = no λ { (_ , ()) }
lookup (Γ ▸ A) zero    = yes (A , Z)
lookup (Γ ▸ A) (suc x) with lookup Γ x
... | yes (B , p) = yes (B , S p)
... | no ¬p       = no λ { (B , S p) → ¬p (B , p) }

-- Views on a type's outermost constructor.
Arrow Prod Sum : Ty → Set
Arrow T = Σ Ty λ A → Σ Ty λ B → T ≡ A ⇒ B
Prod  T = Σ Ty λ A → Σ Ty λ B → T ≡ A ⊗ B
Sum   T = Σ Ty λ A → Σ Ty λ B → T ≡ A ⊕ B

arrow? : ∀ T → Dec (Arrow T)
arrow? (A ⇒ B) = yes (A , B , refl)
arrow? bool    = no λ { (_ , _ , ()) }
arrow? (_ ⊗ _) = no λ { (_ , _ , ()) }
arrow? (_ ⊕ _) = no λ { (_ , _ , ()) }

prod? : ∀ T → Dec (Prod T)
prod? (A ⊗ B) = yes (A , B , refl)
prod? bool    = no λ { (_ , _ , ()) }
prod? (_ ⇒ _) = no λ { (_ , _ , ()) }
prod? (_ ⊕ _) = no λ { (_ , _ , ()) }

sum? : ∀ T → Dec (Sum T)
sum? (A ⊕ B) = yes (A , B , refl)
sum? bool    = no λ { (_ , _ , ()) }
sum? (_ ⇒ _) = no λ { (_ , _ , ()) }
sum? (_ ⊗ _) = no λ { (_ , _ , ()) }

bool≢ : ∀ {A B} → A ≡ bool → B ≡ bool → A ≡ B
bool≢ refl refl = refl

infer : ∀ Γ t → Dec (Typable Γ t)
infer Γ (var x) with lookup Γ x
... | yes (A , p) = yes (A , ⊢var p)
... | no ¬p       = no λ { (A , ⊢var p) → ¬p (A , p) }
infer Γ (lam A t) with infer (Γ ▸ A) t
... | yes (B , d) = yes (A ⇒ B , ⊢lam d)
... | no ¬d       = no λ { (_ , ⊢lam d) → ¬d (_ , d) }
infer Γ (t · u) with infer Γ t | infer Γ u
... | no ¬d      | _          = no λ { (_ , ⊢app d _) → ¬d (_ , d) }
... | yes _      | no ¬e      = no λ { (_ , ⊢app _ e) → ¬e (_ , e) }
... | yes (T , d) | yes (U , e) with arrow? T
...   | no ¬f = no λ { (_ , ⊢app d′ _) → ¬f (_ , _ , unique d d′) }
...   | yes (A , B , refl) with A ≟ U
...     | yes refl = yes (B , ⊢app d e)
...     | no A≢U   = no λ { (_ , ⊢app d′ e′) →
                       A≢U (trans (⇒-injˡ (unique d d′)) (unique e′ e)) }
infer Γ true  = yes (bool , ⊢true)
infer Γ false = yes (bool , ⊢false)
infer Γ (if c then a else b) with infer Γ c | infer Γ a | infer Γ b
... | no ¬c      | _          | _          = no λ { (_ , ⊢if c _ _) → ¬c (_ , c) }
... | yes _      | no ¬a      | _          = no λ { (_ , ⊢if _ a _) → ¬a (_ , a) }
... | yes _      | yes _      | no ¬b      = no λ { (_ , ⊢if _ _ b) → ¬b (_ , b) }
... | yes (T , c) | yes (A , a) | yes (B , b) with T ≟ bool | A ≟ B
...   | no T≢bool | _ = no λ { (_ , ⊢if c′ _ _) → T≢bool (unique c c′) }
...   | yes _ | no A≢B = no λ { (_ , ⊢if _ a′ b′) →
                           A≢B (trans (unique a a′) (unique b′ b)) }
...   | yes refl | yes refl = yes (A , ⊢if c a b)
infer Γ ⟨ a , b ⟩ with infer Γ a | infer Γ b
... | yes (A , d) | yes (B , e) = yes (A ⊗ B , ⊢pair d e)
... | no ¬d       | _           = no λ { (_ , ⊢pair d _) → ¬d (_ , d) }
... | yes _       | no ¬e       = no λ { (_ , ⊢pair _ e) → ¬e (_ , e) }
infer Γ (π₁ t) with infer Γ t
... | no ¬d = no λ { (_ , ⊢fst d) → ¬d (_ , d) }
... | yes (T , d) with prod? T
...   | yes (A , B , refl) = yes (A , ⊢fst d)
...   | no ¬p = no λ { (_ , ⊢fst d′) → ¬p (_ , _ , unique d d′) }
infer Γ (π₂ t) with infer Γ t
... | no ¬d = no λ { (_ , ⊢snd d) → ¬d (_ , d) }
... | yes (T , d) with prod? T
...   | yes (A , B , refl) = yes (B , ⊢snd d)
...   | no ¬p = no λ { (_ , ⊢snd d′) → ¬p (_ , _ , unique d d′) }
infer Γ (inl B t) with infer Γ t
... | yes (A , d) = yes (A ⊕ B , ⊢inl d)
... | no ¬d       = no λ { (_ , ⊢inl d) → ¬d (_ , d) }
infer Γ (inr A t) with infer Γ t
... | yes (B , d) = yes (A ⊕ B , ⊢inr d)
... | no ¬d       = no λ { (_ , ⊢inr d) → ¬d (_ , d) }
infer Γ (case t of l ∣ r) with infer Γ t
... | no ¬d = no λ { (_ , ⊢case d _ _) → ¬d (_ , d) }
... | yes (T , d) with sum? T
...   | no ¬s = no λ { (_ , ⊢case d′ _ _) → ¬s (_ , _ , unique d d′) }
...   | yes (A , B , refl) with infer (Γ ▸ A) l | infer (Γ ▸ B) r
...     | no ¬l | _ = no λ { (C , e) → ¬l (C , fst (inv-case d e)) }
...     | yes _ | no ¬r = no λ { (C , e) → ¬r (C , snd (inv-case d e)) }
...     | yes (C , l′) | yes (D , r′) with C ≟ D
...       | yes refl = yes (C , ⊢case d l′ r′)
...       | no C≢D = no λ { (E , e) →
                       C≢D (trans (unique l′ (fst (inv-case d e)))
                                  (unique (snd (inv-case d e)) r′)) }

-- Checking against a given type is decidable too.
check : ∀ Γ t A → Dec (Γ ⊢ t ∶ A)
check Γ t A with infer Γ t
... | no ¬d = no λ d → ¬d (A , d)
... | yes (B , d) with B ≟ A
...   | yes refl = yes d
...   | no B≢A   = no λ d′ → B≢A (unique d d′)

------------------------------------------------------------------------
-- Renaming and substitution preserve types

ext : (Nat → Nat) → Nat → Nat
ext ρ zero    = zero
ext ρ (suc x) = suc (ρ x)

rename : (Nat → Nat) → Term → Term
rename ρ (var x)          = var (ρ x)
rename ρ (lam A t)        = lam A (rename (ext ρ) t)
rename ρ (t · u)          = rename ρ t · rename ρ u
rename ρ true             = true
rename ρ false            = false
rename ρ (if c then a else b) = if rename ρ c then rename ρ a else rename ρ b
rename ρ ⟨ a , b ⟩        = ⟨ rename ρ a , rename ρ b ⟩
rename ρ (π₁ t)           = π₁ (rename ρ t)
rename ρ (π₂ t)           = π₂ (rename ρ t)
rename ρ (inl B t)        = inl B (rename ρ t)
rename ρ (inr A t)        = inr A (rename ρ t)
rename ρ (case t of l ∣ r) = case rename ρ t of rename (ext ρ) l ∣ rename (ext ρ) r

exts : (Nat → Term) → Nat → Term
exts σ zero    = var zero
exts σ (suc x) = rename suc (σ x)

subst : (Nat → Term) → Term → Term
subst σ (var x)          = σ x
subst σ (lam A t)        = lam A (subst (exts σ) t)
subst σ (t · u)          = subst σ t · subst σ u
subst σ true             = true
subst σ false            = false
subst σ (if c then a else b) = if subst σ c then subst σ a else subst σ b
subst σ ⟨ a , b ⟩        = ⟨ subst σ a , subst σ b ⟩
subst σ (π₁ t)           = π₁ (subst σ t)
subst σ (π₂ t)           = π₂ (subst σ t)
subst σ (inl B t)        = inl B (subst σ t)
subst σ (inr A t)        = inr A (subst σ t)
subst σ (case t of l ∣ r) = case subst σ t of subst (exts σ) l ∣ subst (exts σ) r

_[_] : Term → Term → Term
t [ u ] = subst σ t
  where
  σ : Nat → Term
  σ zero    = u
  σ (suc x) = var x

Ren-ok : Ctx → Ctx → (Nat → Nat) → Set
Ren-ok Γ Δ ρ = ∀ {x A} → Γ ∋ x ∶ A → Δ ∋ ρ x ∶ A

Sub-ok : Ctx → Ctx → (Nat → Term) → Set
Sub-ok Γ Δ σ = ∀ {x A} → Γ ∋ x ∶ A → Δ ⊢ σ x ∶ A

ext-ok : ∀ {Γ Δ ρ B} → Ren-ok Γ Δ ρ → Ren-ok (Γ ▸ B) (Δ ▸ B) (ext ρ)
ext-ok r Z     = Z
ext-ok r (S p) = S (r p)

rename-ok : ∀ {Γ Δ ρ t A} → Ren-ok Γ Δ ρ → Γ ⊢ t ∶ A → Δ ⊢ rename ρ t ∶ A
rename-ok r (⊢var p)     = ⊢var (r p)
rename-ok r (⊢lam d)     = ⊢lam (rename-ok (ext-ok r) d)
rename-ok r (⊢app d e)   = ⊢app (rename-ok r d) (rename-ok r e)
rename-ok r ⊢true        = ⊢true
rename-ok r ⊢false       = ⊢false
rename-ok r (⊢if c a b)  = ⊢if (rename-ok r c) (rename-ok r a) (rename-ok r b)
rename-ok r (⊢pair a b)  = ⊢pair (rename-ok r a) (rename-ok r b)
rename-ok r (⊢fst d)     = ⊢fst (rename-ok r d)
rename-ok r (⊢snd d)     = ⊢snd (rename-ok r d)
rename-ok r (⊢inl d)     = ⊢inl (rename-ok r d)
rename-ok r (⊢inr d)     = ⊢inr (rename-ok r d)
rename-ok r (⊢case d l m) =
  ⊢case (rename-ok r d) (rename-ok (ext-ok r) l) (rename-ok (ext-ok r) m)

exts-ok : ∀ {Γ Δ σ B} → Sub-ok Γ Δ σ → Sub-ok (Γ ▸ B) (Δ ▸ B) (exts σ)
exts-ok s Z     = ⊢var Z
exts-ok s (S p) = rename-ok S (s p)

subst-ok : ∀ {Γ Δ σ t A} → Sub-ok Γ Δ σ → Γ ⊢ t ∶ A → Δ ⊢ subst σ t ∶ A
subst-ok s (⊢var p)     = s p
subst-ok s (⊢lam d)     = ⊢lam (subst-ok (exts-ok s) d)
subst-ok s (⊢app d e)   = ⊢app (subst-ok s d) (subst-ok s e)
subst-ok s ⊢true        = ⊢true
subst-ok s ⊢false       = ⊢false
subst-ok s (⊢if c a b)  = ⊢if (subst-ok s c) (subst-ok s a) (subst-ok s b)
subst-ok s (⊢pair a b)  = ⊢pair (subst-ok s a) (subst-ok s b)
subst-ok s (⊢fst d)     = ⊢fst (subst-ok s d)
subst-ok s (⊢snd d)     = ⊢snd (subst-ok s d)
subst-ok s (⊢inl d)     = ⊢inl (subst-ok s d)
subst-ok s (⊢inr d)     = ⊢inr (subst-ok s d)
subst-ok s (⊢case d l m) =
  ⊢case (subst-ok s d) (subst-ok (exts-ok s) l) (subst-ok (exts-ok s) m)

-- Substituting a well-typed term for the innermost variable.
[]-ok : ∀ {Γ t u A B} → Γ ▸ B ⊢ t ∶ A → Γ ⊢ u ∶ B → Γ ⊢ t [ u ] ∶ A
[]-ok {Γ} {B = B} d e = subst-ok σ-ok d
  where
  σ-ok : ∀ {x A} → Γ ▸ B ∋ x ∶ A → Γ ⊢ _ ∶ A
  σ-ok Z     = e
  σ-ok (S p) = ⊢var p

------------------------------------------------------------------------
-- Call-by-value small-step semantics

data Value : Term → Set where
  V-lam   : ∀ {A t} → Value (lam A t)
  V-true  : Value true
  V-false : Value false
  V-pair  : ∀ {a b} → Value a → Value b → Value ⟨ a , b ⟩
  V-inl   : ∀ {B t} → Value t → Value (inl B t)
  V-inr   : ∀ {A t} → Value t → Value (inr A t)

infix 2 _⟶_
data _⟶_ : Term → Term → Set where
  ξ-app₁  : ∀ {t t′ u} → t ⟶ t′ → t · u ⟶ t′ · u
  ξ-app₂  : ∀ {v u u′} → Value v → u ⟶ u′ → v · u ⟶ v · u′
  β-lam   : ∀ {A t v} → Value v → lam A t · v ⟶ t [ v ]
  ξ-if    : ∀ {c c′ a b} → c ⟶ c′ → if c then a else b ⟶ if c′ then a else b
  β-true  : ∀ {a b} → if true then a else b ⟶ a
  β-false : ∀ {a b} → if false then a else b ⟶ b
  ξ-pair₁ : ∀ {a a′ b} → a ⟶ a′ → ⟨ a , b ⟩ ⟶ ⟨ a′ , b ⟩
  ξ-pair₂ : ∀ {a b b′} → Value a → b ⟶ b′ → ⟨ a , b ⟩ ⟶ ⟨ a , b′ ⟩
  ξ-fst   : ∀ {t t′} → t ⟶ t′ → π₁ t ⟶ π₁ t′
  ξ-snd   : ∀ {t t′} → t ⟶ t′ → π₂ t ⟶ π₂ t′
  β-fst   : ∀ {a b} → Value a → Value b → π₁ ⟨ a , b ⟩ ⟶ a
  β-snd   : ∀ {a b} → Value a → Value b → π₂ ⟨ a , b ⟩ ⟶ b
  ξ-inl   : ∀ {B t t′} → t ⟶ t′ → inl B t ⟶ inl B t′
  ξ-inr   : ∀ {A t t′} → t ⟶ t′ → inr A t ⟶ inr A t′
  ξ-case  : ∀ {t t′ l r} → t ⟶ t′ → case t of l ∣ r ⟶ case t′ of l ∣ r
  β-inl   : ∀ {B v l r} → Value v → case inl B v of l ∣ r ⟶ l [ v ]
  β-inr   : ∀ {A v l r} → Value v → case inr A v of l ∣ r ⟶ r [ v ]

------------------------------------------------------------------------
-- Type safety: preservation and progress

preservation : ∀ {Γ t t′ A} → Γ ⊢ t ∶ A → t ⟶ t′ → Γ ⊢ t′ ∶ A
preservation (⊢app d e)        (ξ-app₁ s)    = ⊢app (preservation d s) e
preservation (⊢app d e)        (ξ-app₂ _ s)  = ⊢app d (preservation e s)
preservation (⊢app (⊢lam d) e) (β-lam _)     = []-ok d e
preservation (⊢if c a b)       (ξ-if s)      = ⊢if (preservation c s) a b
preservation (⊢if c a b)       β-true        = a
preservation (⊢if c a b)       β-false       = b
preservation (⊢pair a b)       (ξ-pair₁ s)   = ⊢pair (preservation a s) b
preservation (⊢pair a b)       (ξ-pair₂ _ s) = ⊢pair a (preservation b s)
preservation (⊢fst d)          (ξ-fst s)     = ⊢fst (preservation d s)
preservation (⊢snd d)          (ξ-snd s)     = ⊢snd (preservation d s)
preservation (⊢fst (⊢pair a b)) (β-fst _ _)  = a
preservation (⊢snd (⊢pair a b)) (β-snd _ _)  = b
preservation (⊢inl d)          (ξ-inl s)     = ⊢inl (preservation d s)
preservation (⊢inr d)          (ξ-inr s)     = ⊢inr (preservation d s)
preservation (⊢case d l r)     (ξ-case s)    = ⊢case (preservation d s) l r
preservation (⊢case (⊢inl d) l r) (β-inl _)  = []-ok l d
preservation (⊢case (⊢inr d) l r) (β-inr _)  = []-ok r d

data Progress (t : Term) : Set where
  done : Value t → Progress t
  step : ∀ {t′} → t ⟶ t′ → Progress t

-- A closed, well-typed term is a value or takes a step: it is never stuck.
progress : ∀ {t A} → ∅ ⊢ t ∶ A → Progress t
progress (⊢var ())
progress (⊢lam d) = done V-lam
progress (⊢app d e) with progress d
... | step s = step (ξ-app₁ s)
... | done v with progress e
...   | step s = step (ξ-app₂ v s)
...   | done w with d | v
...     | ⊢lam _ | V-lam = step (β-lam w)
progress ⊢true  = done V-true
progress ⊢false = done V-false
progress (⊢if c a b) with progress c
... | step s = step (ξ-if s)
... | done v with c | v
...   | ⊢true  | V-true  = step β-true
...   | ⊢false | V-false = step β-false
progress (⊢pair a b) with progress a
... | step s = step (ξ-pair₁ s)
... | done v with progress b
...   | step s = step (ξ-pair₂ v s)
...   | done w = done (V-pair v w)
progress (⊢fst d) with progress d
... | step s = step (ξ-fst s)
... | done v with d | v
...   | ⊢pair _ _ | V-pair a b = step (β-fst a b)
progress (⊢snd d) with progress d
... | step s = step (ξ-snd s)
... | done v with d | v
...   | ⊢pair _ _ | V-pair a b = step (β-snd a b)
progress (⊢inl d) with progress d
... | step s = step (ξ-inl s)
... | done v = done (V-inl v)
progress (⊢inr d) with progress d
... | step s = step (ξ-inr s)
... | done v = done (V-inr v)
progress (⊢case d l r) with progress d
... | step s = step (ξ-case s)
... | done v with d | v
...   | ⊢inl _ | V-inl w = step (β-inl w)
...   | ⊢inr _ | V-inr w = step (β-inr w)

infix 2 _⟶*_
data _⟶*_ : Term → Term → Set where
  stop : ∀ {t} → t ⟶* t
  _∷_  : ∀ {t u v} → t ⟶ u → u ⟶* v → t ⟶* v

-- Type soundness: whatever a well-typed program reduces to is not stuck.
safety : ∀ {t t′ A} → ∅ ⊢ t ∶ A → t ⟶* t′ → Progress t′
safety d stop     = progress d
safety d (s ∷ ss) = safety (preservation d s) ss

------------------------------------------------------------------------
-- An evaluator built from progress and preservation

data Steps (t : Term) : Set where
  finished   : Value t → Steps t
  out-of-gas : Steps t
  next       : ∀ {u} → t ⟶ u → Steps u → Steps t

evaluate : ∀ {t A} → Nat → ∅ ⊢ t ∶ A → Steps t
evaluate zero    d = out-of-gas
evaluate (suc g) d with progress d
... | done v = finished v
... | step s = next s (evaluate g (preservation d s))

result : ∀ {t} → Steps t → Maybe Term
result {t} (finished _) = just t
result out-of-gas       = nothing
result (next _ s)       = result s

------------------------------------------------------------------------
-- Examples

typeOf : ∀ {Γ t} → Dec (Typable Γ t) → Maybe Ty
typeOf (yes (A , _)) = just A
typeOf (no _)        = nothing

derivation : ∀ {Γ t} → Dec (Typable Γ t) → Set
derivation {Γ} {t} (yes (A , _)) = Γ ⊢ t ∶ A
derivation         (no _)        = ⊤

-- Extract the derivation that `infer` found.
typed : ∀ {Γ} t → derivation (infer Γ t)
typed {Γ} t with infer Γ t
... | yes (_ , d) = d
... | no _        = tt

swap : Term
swap = lam (bool ⊗ bool) ⟨ π₂ (var 0) , π₁ (var 0) ⟩

swap-type : typeOf (infer ∅ swap) ≡ just (bool ⊗ bool ⇒ bool ⊗ bool)
swap-type = refl

-- `not` via a sum: inl means true, inr means false.
choose : Term
choose = lam (bool ⊕ bool) (case var 0 of false ∣ true)

ill-typed : typeOf (infer ∅ (true · false)) ≡ nothing
ill-typed = refl

mismatch : typeOf (infer ∅ (if true then true else ⟨ true , true ⟩)) ≡ nothing
mismatch = refl

swaps : result (evaluate 10 (typed {∅} (swap · ⟨ true , false ⟩))) ≡ just ⟨ false , true ⟩
swaps = refl

chooses : result (evaluate 10 (typed {∅} (choose · inl bool false))) ≡ just false
chooses = refl
