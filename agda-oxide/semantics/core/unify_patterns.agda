{-# OPTIONS --safe --without-K #-}

module unify_patterns where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import unify_arguments using (trans; cong)

------------------------------------------------------------------------
-- The pattern fragment has exactly one solution

-- A metavariable may be solved from ?m x₀ … xₙ = t only when the spine is
-- distinct variables and t mentions no other variable. Then renaming t is
-- the one solution. Outside that fragment a solution may not exist, or
-- may not be the only one, so committing to one proves more than the
-- equation says.
--
-- The model is semantic. Variables take values in an arbitrary set V, a
-- term t is any function of the environment, and "t mentions only the
-- variables xs" means that t's value depends only on theirs. A solution is
-- a function of the spine's values (the metavariable is closed over its
-- own context, which the model leaves out). It proves that a solution
-- exists when t depends only on the spine, that two solutions agree on
-- every argument list of the spine's length when the spine is distinct,
-- and, on ℕ, that a constructor in the spine loses uniqueness and a
-- variable outside the spine leaves no solution. Repeated variables are
-- the examples `first` and `second` above. Syntax, the occurs check,
-- pruning, types, and postponement are not modelled; `rename.agda`
-- specifies how positions are found. This is a specification of the rule,
-- not a proof about `unify.ml`.

module PatternFragment {V : Set} (default : V) where
  data Empty : Set where

  Env : Set
  Env = ℕ → V

  data _∈_ (y : ℕ) : List ℕ → Set where
    here : ∀ {xs} → y ∈ (y ∷ xs)
    there : ∀ {x xs} → y ∈ xs → y ∈ (x ∷ xs)

  data Distinct : List ℕ → Set where
    [] : Distinct []
    _∷_ : ∀ {x xs} → (x ∈ xs → Empty) → Distinct xs → Distinct (x ∷ xs)

  map : Env → List ℕ → List V
  map ρ [] = []
  map ρ (x ∷ xs) = ρ x ∷ map ρ xs

  count : ∀ {A : Set} → List A → ℕ
  count [] = 0
  count (_ ∷ as) = suc (count as)

  -- t depends only on the variables xs.
  Within : List ℕ → (Env → V) → Set
  Within xs t = ∀ ρ ρ′ → (∀ y → y ∈ xs → ρ y ≡ ρ′ y) → t ρ ≡ t ρ′

  -- f solves ?m xs = t under every environment.
  Solves : List ℕ → (Env → V) → (List V → V) → Set
  Solves xs t f = ∀ ρ → f (map ρ xs) ≡ t ρ

  -- The environment that gives each spine variable its argument.
  assign : List ℕ → List V → Env
  assign (x ∷ xs) (v ∷ vs) y with y == x
  ... | true = v
  ... | false = assign xs vs y
  assign _ _ y = default

  sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
  sym refl = refl

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero p = refl
  ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  -- Renaming t is a solution: the arguments, read back, are the values.
  assign-map : ∀ ρ xs y → y ∈ xs → assign xs (map ρ xs) y ≡ ρ y
  assign-map ρ (x ∷ xs) y inside with y == x in at
  ... | true = cong ρ (sym (==-sound y x at))
  assign-map ρ (x ∷ xs) y here | false with trans (sym (==-refl y)) at
  ... | ()
  assign-map ρ (x ∷ xs) y (there inside) | false = assign-map ρ xs y inside

  rename : List ℕ → (Env → V) → List V → V
  rename xs t vs = t (assign xs vs)

  exists : ∀ xs t → Within xs t → Solves xs t (rename xs t)
  exists xs t within ρ = within (assign xs (map ρ xs)) ρ (assign-map ρ xs)

  -- With a distinct spine, every argument list is the spine's values in some
  -- environment, so two solutions agree everywhere.
  skip-head : ∀ x xs vs v y → (x ∈ xs → Empty) → y ∈ xs →
    assign (x ∷ xs) (v ∷ vs) y ≡ assign xs vs y
  skip-head x xs vs v y fresh inside with y == x in at
  ... | false = refl
  ... | true with ==-sound y x at
  ...   | refl with fresh inside
  ...     | ()

  map-cong : ∀ ρ ρ′ xs → (∀ y → y ∈ xs → ρ y ≡ ρ′ y) → map ρ xs ≡ map ρ′ xs
  map-cong ρ ρ′ [] agree = refl
  map-cong ρ ρ′ (x ∷ xs) agree =
    cong₂′ (agree x here) (map-cong ρ ρ′ xs (λ y inside → agree y (there inside)))
    where
    cong₂′ : ∀ {a b : V} {as bs : List V} → a ≡ b → as ≡ bs → (a ∷ as) ≡ (b ∷ bs)
    cong₂′ refl refl = refl

  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

  map-assign : ∀ xs vs → Distinct xs → count vs ≡ count xs → map (assign xs vs) xs ≡ vs
  map-assign [] [] [] same = refl
  map-assign (x ∷ xs) (v ∷ vs) (fresh ∷ distinct) same
    rewrite ==-refl x =
    cong (v ∷_)
      (trans (map-cong (assign (x ∷ xs) (v ∷ vs)) (assign xs vs) xs
               (λ y inside → skip-head x xs vs v y fresh inside))
        (map-assign xs vs distinct (suc-injective same)))

  unique : ∀ xs t f g → Distinct xs → Solves xs t f → Solves xs t g →
    ∀ vs → count vs ≡ count xs → f vs ≡ g vs
  unique xs t f g distinct f-solves g-solves vs same =
    trans (cong f (sym (map-assign xs vs distinct same)))
      (trans (f-solves (assign xs vs))
        (trans (sym (g-solves (assign xs vs))) (cong g (map-assign xs vs distinct same))))

-- Outside the fragment, on ℕ. A constructor in the spine, ?m (suc x) = x,
-- says nothing about ?m 0: these two functions both solve it and differ.
pred₁ pred₂ : ℕ → ℕ
pred₁ zero = zero
pred₁ (suc n) = n
pred₂ zero = suc zero
pred₂ (suc n) = n

pred₁-solves : ∀ x → pred₁ (suc x) ≡ x
pred₁-solves x = refl

pred₂-solves : ∀ x → pred₂ (suc x) ≡ x
pred₂-solves x = refl

preds-differ : pred₁ zero ≡ pred₂ zero → zero ≡ suc zero
preds-differ p = p

-- A variable outside the spine, ?m x = y, has no solution at all.
data Never : Set where

outside : (f : ℕ → ℕ) → (∀ x y → f x ≡ y) → Never
outside f solves = absurd (trans (flip (solves 0 0)) (solves 0 1))
  where
  flip : ∀ {a b : ℕ} → a ≡ b → b ≡ a
  flip refl = refl
  absurd : 0 ≡ 1 → Never
  absurd ()
