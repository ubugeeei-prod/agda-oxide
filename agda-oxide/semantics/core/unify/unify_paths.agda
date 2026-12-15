{-# OPTIONS --safe --without-K #-}

module unify_paths where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import unify_arguments using (trans; cong)

------------------------------------------------------------------------
-- Interval conversion compares disjunctive normal forms

-- `unify_interval` decides an equation between two interval expressions
-- as upstream's `compareInterval` does. `interval_form` turns each side
-- into a disjunction of conjunctions of literals, an atom with a polarity:
-- negation moves inwards, ∧ distributes over ∨, and ∨ concatenates.
-- `interval_below l r` holds when every clause of l contains all the
-- literals of some clause of r. The two sides are equal when each is
-- below the other.
--
-- The model reads an expression in the four-element De Morgan algebra
-- `M`, with 0 < a, b < 1, a and b incomparable, and ~a = a, ~b = b. M
-- generates the variety of De Morgan algebras (Kalman, 1958), so two
-- expressions are equal in the free De Morgan algebra on their atoms
-- exactly when they agree under every valuation of the atoms in M. This
-- fact is cited, not proved. The section proves:
--
-- * `form-sound`: a normal form has the value of its expression.
-- * `below-sound`: `below l r` gives ⟦l⟧ ≤ ⟦r⟧ under every valuation, so
--   `convertible-sound` gives equal values when both directions hold.
-- * `below-complete`: when `below l r` fails, a clause of l has no clause
--   of r among its literals. The valuation `split` built from that clause
--   separates the two sides, so `convertible-complete` gives the converse.
-- * Evaluated: `i ∨ ~ i` is not `i1` and `i ∧ ~ i` is not `i0`; the
--   valuation i = a shows it.
--
-- Atoms are numbered and compared by number, where `unify.ml` compares
-- them by conversion. The model omits metavariables, postponement, the
-- step budget, and which mismatches are final. It is a specification of
-- the algorithm, not a refinement proof of `unify.ml`.
module IntervalConversion where
  open import unify_interval public
    using (_&&_; _||_; not; M; o; a; b; l; _⊓ᵐ_; _⊔ᵐ_; ¬ᵐ; eqM; eqM-sound; every;
           &&-left; &&-right; every-sound; law1; law2; law3; ⊓ᵐ-assoc; ⊔ᵐ-assoc;
           ⊓ᵐ-distrib-left; ⊓ᵐ-distrib-right; ⊓ᵐ-unit; ⊔ᵐ-unit; ⊓ᵐ-zero; ¬-⊓ᵐ; ¬-⊔ᵐ;
           ¬-¬; ⊔ᵐ-comm; ⊔ᵐ-distrib; _≤_; sym; cong₂; ≤-trans; ≤-antisym; ≤-lub;
           ≤-glb; ≤-left; ≤-right; ⊓ᵐ-left; ⊓ᵐ-right; ≤-top)

  -- Interval expressions and their values.
  infixr 6 _∧_
  infixr 5 _∨_

  data I : Set where
    i0 i1 : I
    atom : ℕ → I
    _∧_ _∨_ : I → I → I
    ~_ : I → I

  ⟦_⟧ : I → (ℕ → M) → M
  ⟦ i0 ⟧ ρ = o
  ⟦ i1 ⟧ ρ = l
  ⟦ atom x ⟧ ρ = ρ x
  ⟦ e ∧ f ⟧ ρ = ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  ⟦ e ∨ f ⟧ ρ = ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  ⟦ ~ e ⟧ ρ = ¬ᵐ (⟦ e ⟧ ρ)

  -- Normal forms: disjunctions of conjunctions of literals.
  data Lit : Set where
    lit : ℕ → Bool → Lit

  Clause Form : Set
  Clause = List Lit
  Form = List Clause

  infixr 5 _++_
  _++_ : ∀ {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  polar : Bool → M → M
  polar true x = x
  polar false x = ¬ᵐ x

  literal : (ℕ → M) → Lit → M
  literal ρ (lit x p) = polar p (ρ x)

  clause : (ℕ → M) → Clause → M
  clause ρ [] = l
  clause ρ (t ∷ c) = literal ρ t ⊓ᵐ clause ρ c

  value : (ℕ → M) → Form → M
  value ρ [] = o
  value ρ (c ∷ f) = clause ρ c ⊔ᵐ value ρ f

  prefix : Clause → Form → Form
  prefix c [] = []
  prefix c (d ∷ g) = (c ++ d) ∷ prefix c g

  meet : Form → Form → Form
  meet [] g = []
  meet (c ∷ f) g = prefix c g ++ meet f g

  -- `interval_form`.
  form : I → Bool → Form
  form i0 true = []
  form i0 false = [] ∷ []
  form i1 true = [] ∷ []
  form i1 false = []
  form (atom x) p = (lit x p ∷ []) ∷ []
  form (~ e) p = form e (not p)
  form (e ∧ f) true = meet (form e true) (form f true)
  form (e ∧ f) false = form e false ++ form f false
  form (e ∨ f) true = form e true ++ form f true
  form (e ∨ f) false = meet (form e false) (form f false)

  value-++ : ∀ ρ f g → value ρ (f ++ g) ≡ value ρ f ⊔ᵐ value ρ g
  value-++ ρ [] g = refl
  value-++ ρ (c ∷ f) g =
    trans (cong (clause ρ c ⊔ᵐ_) (value-++ ρ f g))
      (sym (⊔ᵐ-assoc (clause ρ c) (value ρ f) (value ρ g)))

  clause-++ : ∀ ρ c d → clause ρ (c ++ d) ≡ clause ρ c ⊓ᵐ clause ρ d
  clause-++ ρ [] d = refl
  clause-++ ρ (t ∷ c) d =
    trans (cong (literal ρ t ⊓ᵐ_) (clause-++ ρ c d))
      (sym (⊓ᵐ-assoc (literal ρ t) (clause ρ c) (clause ρ d)))

  value-prefix : ∀ ρ c g → value ρ (prefix c g) ≡ clause ρ c ⊓ᵐ value ρ g
  value-prefix ρ c [] = sym (⊓ᵐ-zero (clause ρ c))
  value-prefix ρ c (d ∷ g) =
    trans (cong₂ _⊔ᵐ_ (clause-++ ρ c d) (value-prefix ρ c g))
      (sym (⊓ᵐ-distrib-left (clause ρ c) (clause ρ d) (value ρ g)))

  value-meet : ∀ ρ f g → value ρ (meet f g) ≡ value ρ f ⊓ᵐ value ρ g
  value-meet ρ [] g = refl
  value-meet ρ (c ∷ f) g =
    trans (value-++ ρ (prefix c g) (meet f g))
      (trans (cong₂ _⊔ᵐ_ (value-prefix ρ c g) (value-meet ρ f g))
        (sym (⊓ᵐ-distrib-right (value ρ g) (clause ρ c) (value ρ f))))

  single : ∀ x → (x ⊓ᵐ l) ⊔ᵐ o ≡ x
  single x = trans (⊔ᵐ-unit (x ⊓ᵐ l)) (⊓ᵐ-unit x)

  -- A normal form has the value of its expression.
  form-sound : ∀ e p ρ → value ρ (form e p) ≡ polar p (⟦ e ⟧ ρ)
  form-sound i0 true ρ = refl
  form-sound i0 false ρ = refl
  form-sound i1 true ρ = refl
  form-sound i1 false ρ = refl
  form-sound (atom x) p ρ = single (polar p (ρ x))
  form-sound (~ e) true ρ = form-sound e false ρ
  form-sound (~ e) false ρ = trans (form-sound e true ρ) (sym (¬-¬ (⟦ e ⟧ ρ)))
  form-sound (e ∧ f) true ρ =
    trans (value-meet ρ (form e true) (form f true))
      (cong₂ _⊓ᵐ_ (form-sound e true ρ) (form-sound f true ρ))
  form-sound (e ∧ f) false ρ =
    trans (value-++ ρ (form e false) (form f false))
      (trans (cong₂ _⊔ᵐ_ (form-sound e false ρ) (form-sound f false ρ))
        (sym (¬-⊓ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))))
  form-sound (e ∨ f) true ρ =
    trans (value-++ ρ (form e true) (form f true))
      (cong₂ _⊔ᵐ_ (form-sound e true ρ) (form-sound f true ρ))
  form-sound (e ∨ f) false ρ =
    trans (value-meet ρ (form e false) (form f false))
      (trans (cong₂ _⊓ᵐ_ (form-sound e false ρ) (form-sound f false ρ))
        (sym (¬-⊔ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))))

  -- `interval_below`.
  same-polarity : Bool → Bool → Bool
  same-polarity true q = q
  same-polarity false q = not q

  lit-eq : Lit → Lit → Bool
  lit-eq (lit x p) (lit y q) = (x == y) && same-polarity p q

  has : Lit → Clause → Bool
  has t [] = false
  has t (s ∷ c) = lit-eq t s || has t c

  within : Clause → Clause → Bool
  within [] c = true
  within (t ∷ d) c = has t c && within d c

  some : Clause → Form → Bool
  some c [] = false
  some c (d ∷ g) = within d c || some c g

  below : Form → Form → Bool
  below [] g = true
  below (c ∷ f) g = some c g && below f g

  convertible : I → I → Bool
  convertible e f = below (form e true) (form f true) && below (form f true) (form e true)

  -- Its answers are sound.
  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

  polarity-sound : ∀ p q → same-polarity p q ≡ true → p ≡ q
  polarity-sound true true _ = refl
  polarity-sound false false _ = refl
  polarity-sound true false ()
  polarity-sound false true ()

  lit-eq-sound : ∀ t s → lit-eq t s ≡ true → t ≡ s
  lit-eq-sound (lit x p) (lit y q) e =
    cong₂ lit (==-sound x y (&&-left e)) (polarity-sound p q (&&-right {x == y} e))

  ||-elim : ∀ {A : Set} x {y} → (x || y) ≡ true → (x ≡ true → A) → (y ≡ true → A) → A
  ||-elim true _ f _ = f refl
  ||-elim false e _ g = g e

  has-sound : ∀ ρ t c → has t c ≡ true → clause ρ c ≤ literal ρ t
  has-sound ρ t [] ()
  has-sound ρ t (s ∷ c) e =
    ||-elim (lit-eq t s) e
      (λ q → found (lit-eq-sound t s q))
      (λ q → ≤-trans (⊓ᵐ-right (literal ρ s) (clause ρ c)) (has-sound ρ t c q))
    where
      found : t ≡ s → clause ρ (s ∷ c) ≤ literal ρ t
      found refl = ⊓ᵐ-left (literal ρ t) (clause ρ c)

  within-sound : ∀ ρ d c → within d c ≡ true → clause ρ c ≤ clause ρ d
  within-sound ρ [] c _ = ≤-top (clause ρ c)
  within-sound ρ (t ∷ d) c e =
    ≤-glb (has-sound ρ t c (&&-left e)) (within-sound ρ d c (&&-right {has t c} e))

  some-sound : ∀ ρ c g → some c g ≡ true → clause ρ c ≤ value ρ g
  some-sound ρ c [] ()
  some-sound ρ c (d ∷ g) e =
    ||-elim (within d c) e
      (λ q → ≤-trans (within-sound ρ d c q) (≤-left (clause ρ d) (value ρ g)))
      (λ q → ≤-trans (some-sound ρ c g q) (≤-right (clause ρ d) (value ρ g)))

  below-sound : ∀ ρ f g → below f g ≡ true → value ρ f ≤ value ρ g
  below-sound ρ [] g _ = refl
  below-sound ρ (c ∷ f) g e =
    ≤-lub (some-sound ρ c g (&&-left e)) (below-sound ρ f g (&&-right {some c g} e))

  convertible-sound : ∀ e f → convertible e f ≡ true → ∀ ρ → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ
  convertible-sound e f c ρ =
    trans (sym (form-sound e true ρ))
      (trans
        (≤-antisym (below-sound ρ (form e true) (form f true) (&&-left c))
          (below-sound ρ (form f true) (form e true)
            (&&-right {below (form e true) (form f true)} c)))
        (form-sound f true ρ))

  -- Completeness. A lattice map h from M onto two values lets a clause's
  -- literals be true and every other literal false.
  h : M → Bool
  h o = false
  h a = true
  h b = false
  h l = true

  eqB : Bool → Bool → Bool
  eqB true q = q
  eqB false q = not q

  eqB-sound : ∀ p q → eqB p q ≡ true → p ≡ q
  eqB-sound true true _ = refl
  eqB-sound false false _ = refl
  eqB-sound true false ()
  eqB-sound false true ()

  h-⊓ᵐ : ∀ x y → h (x ⊓ᵐ y) ≡ (h x && h y)
  h-⊓ᵐ x y =
    eqB-sound _ _
      (every-sound (λ y → eqB (h (x ⊓ᵐ y)) (h x && h y))
        (every-sound (λ x → every (λ y → eqB (h (x ⊓ᵐ y)) (h x && h y))) refl x) y)

  h-⊔ᵐ : ∀ x y → h (x ⊔ᵐ y) ≡ (h x || h y)
  h-⊔ᵐ x y =
    eqB-sound _ _
      (every-sound (λ y → eqB (h (x ⊔ᵐ y)) (h x || h y))
        (every-sound (λ x → every (λ y → eqB (h (x ⊔ᵐ y)) (h x || h y))) refl x) y)

  -- The value of x: a when both literals of x are in the clause, b when
  -- neither is, and otherwise the endpoint that makes the present one true.
  pick : Bool → Bool → M
  pick true true = a
  pick false false = b
  pick true false = l
  pick false true = o

  split : Clause → ℕ → M
  split c x = pick (has (lit x true) c) (has (lit x false) c)

  h-positive : ∀ p q → h (pick p q) ≡ p
  h-positive true true = refl
  h-positive false false = refl
  h-positive true false = refl
  h-positive false true = refl

  h-negative : ∀ p q → h (¬ᵐ (pick p q)) ≡ q
  h-negative true true = refl
  h-negative false false = refl
  h-negative true false = refl
  h-negative false true = refl

  h-literal : ∀ c t → h (literal (split c) t) ≡ has t c
  h-literal c (lit x true) = h-positive (has (lit x true) c) (has (lit x false) c)
  h-literal c (lit x false) = h-negative (has (lit x true) c) (has (lit x false) c)

  h-clause : ∀ c d → h (clause (split c) d) ≡ within d c
  h-clause c [] = refl
  h-clause c (t ∷ d) =
    trans (h-⊓ᵐ (literal (split c) t) (clause (split c) d))
      (cong₂ _&&_ (h-literal c t) (h-clause c d))

  h-value : ∀ c g → h (value (split c) g) ≡ some c g
  h-value c [] = refl
  h-value c (d ∷ g) =
    trans (h-⊔ᵐ (clause (split c) d) (value (split c) g))
      (cong₂ _||_ (h-clause c d) (h-value c g))

  -- A clause holds all of its own literals.
  ||-true : ∀ x → (x || true) ≡ true
  ||-true true = refl
  ||-true false = refl

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  lit-eq-refl : ∀ t → lit-eq t t ≡ true
  lit-eq-refl (lit x true) rewrite ==-refl x = refl
  lit-eq-refl (lit x false) rewrite ==-refl x = refl

  has-there : ∀ t s c → has t c ≡ true → has t (s ∷ c) ≡ true
  has-there t s c e rewrite e = ||-true (lit-eq t s)

  within-there : ∀ s d c → within d c ≡ true → within d (s ∷ c) ≡ true
  within-there s [] c _ = refl
  within-there s (t ∷ d) c e
    rewrite has-there t s c (&&-left e) = within-there s d c (&&-right {has t c} e)

  within-self : ∀ c → within c c ≡ true
  within-self [] = refl
  within-self (t ∷ c) rewrite lit-eq-refl t = within-there t c c (within-self c)

  data Empty : Set where

  data Either′ (A B : Set) : Set where
    left′ : A → Either′ A B
    right′ : B → Either′ A B

  record Separator (f g : Form) : Set where
    constructor separator
    field
      {clause-of} : Clause
      holds : some clause-of f ≡ true
      misses : some clause-of g ≡ false

  &&-false : ∀ x {y} → (x && y) ≡ false → Either′ (x ≡ false) (y ≡ false)
  &&-false true e = right′ e
  &&-false false _ = left′ refl

  some-self : ∀ c f → some c (c ∷ f) ≡ true
  some-self c f rewrite within-self c = refl

  some-there : ∀ c d f → some c f ≡ true → some c (d ∷ f) ≡ true
  some-there c d f e rewrite e = ||-true (within d c)

  separator-there : ∀ {c f g} → Separator f g → Separator (c ∷ f) g
  separator-there {c} {f} (separator {d} h m) = separator (some-there d c f h) m

  below-separator : ∀ f g → below f g ≡ false → Separator f g
  below-separator [] g ()
  below-separator (c ∷ f) g e with &&-false (some c g) e
  ... | left′ m = separator (some-self c f) m
  ... | right′ r = separator-there (below-separator f g r)

  clash : ∀ {x : Bool} → x ≡ true → x ≡ false → Empty
  clash refl ()

  -- A failed `below` has a valuation that separates the two sides.
  below-complete : ∀ f g → (∀ ρ → value ρ f ≡ value ρ g) → below f g ≡ true
  below-complete f g same = settle (below f g) refl
    where
      settle : ∀ r → below f g ≡ r → r ≡ true
      settle true _ = refl
      settle false e with below-separator f g e
      ... | separator {c} holds misses =
        absurd (clash
          (trans (sym (h-value c g))
            (trans (sym (cong h (same (split c)))) (trans (h-value c f) holds)))
          misses)
        where
          absurd : ∀ {A : Set} → Empty → A
          absurd ()

  convertible-complete : ∀ e f → (∀ ρ → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ) → convertible e f ≡ true
  convertible-complete e f same
    rewrite below-complete (form e true) (form f true)
              (λ ρ → trans (form-sound e true ρ) (trans (same ρ) (sym (form-sound f true ρ))))
          | below-complete (form f true) (form e true)
              (λ ρ → trans (form-sound f true ρ) (trans (sym (same ρ)) (sym (form-sound e true ρ))))
    = refl

  -- `i ∨ ~ i` is not `i1`, and `i ∧ ~ i` is not `i0`.
  _ : convertible (atom 0 ∨ ~ atom 0) i1 ≡ false
  _ = refl

  _ : convertible (atom 0 ∧ ~ atom 0) i0 ≡ false
  _ = refl

  _ : ⟦ atom 0 ∨ ~ atom 0 ⟧ (λ _ → a) ≡ a
  _ = refl

  -- De Morgan's laws and distributivity are conversions.
  _ : convertible (~ (atom 0 ∧ atom 1)) (~ atom 0 ∨ ~ atom 1) ≡ true
  _ = refl

  _ : convertible (atom 0 ∧ (atom 1 ∨ atom 2)) ((atom 0 ∧ atom 1) ∨ (atom 0 ∧ atom 2)) ≡ true
  _ = refl

  _ : convertible (atom 0 ∨ (atom 0 ∧ atom 1)) (atom 0) ≡ true
  _ = refl

  -- Compare interval-valued sections on the two faces of a path.
  -- Only the selected dimension is fixed. The remaining coordinates,
  -- including a fresh composition variable, stay arbitrary.
  module PathBoundary where
    replace : (ℕ → I) → I → I
    replace σ i0 = i0
    replace σ i1 = i1
    replace σ (atom x) = σ x
    replace σ (e ∧ f) = replace σ e ∧ replace σ f
    replace σ (e ∨ f) = replace σ e ∨ replace σ f
    replace σ (~ e) = ~ replace σ e

    replace-sound : ∀ σ ρ τ → (∀ x → ⟦ σ x ⟧ ρ ≡ τ x) →
                    ∀ e → ⟦ replace σ e ⟧ ρ ≡ ⟦ e ⟧ τ
    replace-sound σ ρ τ ok i0 = refl
    replace-sound σ ρ τ ok i1 = refl
    replace-sound σ ρ τ ok (atom x) = ok x
    replace-sound σ ρ τ ok (e ∧ f) =
      cong₂ _⊓ᵐ_ (replace-sound σ ρ τ ok e) (replace-sound σ ρ τ ok f)
    replace-sound σ ρ τ ok (e ∨ f) =
      cong₂ _⊔ᵐ_ (replace-sound σ ρ τ ok e) (replace-sound σ ρ τ ok f)
    replace-sound σ ρ τ ok (~ e) = cong ¬ᵐ (replace-sound σ ρ τ ok e)

    fix : ℕ → I → ℕ → I
    fix x v y with x == y
    ... | true = v
    ... | false = atom y

    fixed : ∀ x v ρ → ⟦ v ⟧ ρ ≡ ρ x → ∀ y → ⟦ fix x v y ⟧ ρ ≡ ρ y
    fixed x v ρ eq y with x == y in hit
    ... | true = trans eq (cong ρ (==-sound x y hit))
    ... | false = refl

    at : ℕ → I → I → I → Bool
    at x v e f = convertible (replace (fix x v) e) (replace (fix x v) f)

    at-sound : ∀ x v e f → at x v e f ≡ true →
               ∀ ρ → ⟦ v ⟧ ρ ≡ ρ x → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ
    at-sound x v e f ok ρ eq =
      trans (sym (replace-sound (fix x v) ρ ρ (fixed x v ρ eq) e))
        (trans (convertible-sound (replace (fix x v) e) (replace (fix x v) f) ok ρ)
          (replace-sound (fix x v) ρ ρ (fixed x v ρ eq) f))

    On : M → Set
    On i = (i ⊔ᵐ ¬ᵐ i) ≡ l

    endpoint : ∀ {A : Set} i → On i → (o ≡ i → A) → (l ≡ i → A) → A
    endpoint o _ lo hi = lo refl
    endpoint a ()
    endpoint b ()
    endpoint l _ lo hi = hi refl

    OnBoundary : ℕ → I → I → Set
    OnBoundary x e f = ∀ ρ → On (ρ x) → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ

    both : ℕ → I → I → Bool
    both x e f = at x i0 e f && at x i1 e f

    sound : ∀ x e f → both x e f ≡ true → OnBoundary x e f
    sound x e f ok ρ on = endpoint (ρ x) on
      (at-sound x i0 e f (&&-left ok) ρ)
      (at-sound x i1 e f (&&-right {at x i0 e f} ok) ρ)

    at-complete : ∀ x v e f → (∀ ρ → On (⟦ v ⟧ ρ)) → OnBoundary x e f → at x v e f ≡ true
    at-complete x v e f on same = convertible-complete (replace σ e) (replace σ f) proof
      where
      σ = fix x v
      τ : (ℕ → M) → ℕ → M
      τ ρ y = ⟦ σ y ⟧ ρ

      covered : ∀ ρ → On (τ ρ x)
      covered ρ rewrite ==-refl x = on ρ

      proof : ∀ ρ → ⟦ replace σ e ⟧ ρ ≡ ⟦ replace σ f ⟧ ρ
      proof ρ = trans (replace-sound σ ρ (τ ρ) (λ _ → refl) e)
        (trans (same (τ ρ) (covered ρ)) (sym (replace-sound σ ρ (τ ρ) (λ _ → refl) f)))

    complete : ∀ x e f → OnBoundary x e f → both x e f ≡ true
    complete x e f same rewrite at-complete x i0 e f (λ _ → refl) same
                              | at-complete x i1 e f (λ _ → refl) same = refl

    -- Both faces matter, and other coordinates must stay free.
    _ : both 0 (atom 0) i0 ≡ false
    _ = refl

    _ : both 0 (atom 0) i1 ≡ false
    _ = refl

    _ : both 1 (atom 0 ∧ (atom 1 ∨ ~ atom 1)) (atom 0) ≡ true
    _ = refl

    _ : both 1 (atom 0 ∨ ~ atom 0) i1 ≡ false
    _ = refl

    -- In [?p x @ i = r x @ i], [x] is the newest binder, but [i] is
    -- the last argument. In the interval fragment, exchanging these
    -- slots must preserve the generic value as well as each face.
    module PointBeforeArgument where
      swap : ℕ → ℕ
      swap zero = 1
      swap (suc zero) = 0
      swap (suc (suc k)) = suc (suc k)

      exchange : I → I
      exchange = replace (λ k → atom (swap k))

      replay : ∀ e ρ → ⟦ exchange e ⟧ (λ k → ρ (swap k)) ≡ ⟦ e ⟧ ρ
      replay e ρ = replace-sound (λ k → atom (swap k)) (λ k → ρ (swap k)) ρ twice e
        where
        twice : ∀ k → ρ (swap (swap k)) ≡ ρ k
        twice zero = refl
        twice (suc zero) = refl
        twice (suc (suc k)) = refl

      face : ∀ v e f → at 0 v (exchange e) (exchange f) ≡ true →
             ∀ ρ → ⟦ v ⟧ (λ k → ρ (swap k)) ≡ ρ 1 → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ
      face v e f ok ρ eq = trans (sym (replay e ρ))
        (trans (at-sound 0 v (exchange e) (exchange f) ok (λ k → ρ (swap k)) eq)
               (replay f ρ))

    -- The image of a glued section must still be compared generically.
    boundary-only : Σ (both 0 (atom 0 ∨ ~ atom 0) i1 ≡ true)
                      (λ _ → convertible (atom 0 ∨ ~ atom 0) i1 ≡ false)
    boundary-only = refl , refl
