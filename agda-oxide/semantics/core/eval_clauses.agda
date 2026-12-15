{-# OPTIONS --safe --without-K #-}

module eval_clauses where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (sym)
open import eval_faces using (module FaceSystems)

------------------------------------------------------------------------
-- Systems written as clauses, and the primPOr chain they compute to

-- The cubical lane elaborates a system `λ { ψ₁ → t₁ ; … ; ψₙ → tₙ }` whose
-- faces ψₖ are conjunctions of literals `x = i0` and `x = i1` on interval
-- variables. It checks every pair of clauses whose combined literals are
-- consistent, builds the right-nested chain `primPOr ψ₁ (ψ₂ ∨ …) t₁ rest`,
-- and compares an unapplied `primPOr` with another value face by face, over
-- the consistent conjunctions of each side's disjunctive normal form. This
-- module states those steps over `FaceSystems` and proves:
--
-- * `checked-coherent`: agreement on every consistent pair of clauses makes
--   the system `Coherent`.
-- * `por-*`: `por`, read pointwise, follows all four reductions of
--   `primPOr`; the reduction at `j = i1` needs the two sides to agree.
-- * `chain-glue`: the right-nested chain equals `glue`.
-- * `dnf-sound`, `dnf-complete`: a face holds at a point exactly when one
--   of the conjunctions of its normal form does.
-- * `facewise-sound`, `facewise-complete`: the face-wise comparison of
--   `por φ ψ u v` with `w` succeeds exactly when the two are equal as
--   partial elements; completeness needs u and v to agree on the overlap.
--
-- Bodies are modeled by their values at points. "Convertible under the
-- combined assignment" is read as equal at every point that satisfies the
-- literals, which conversion implies if it is sound for this reading.
module FaceClauses where
  open FaceSystems using
    (Empty; at0; at1; inside; Point; Face; _=0; _=1; never; _∧ᶠ_; _∨ᶠ_; and; or; is0; is1
    ; holds; T; Partial; Branch; Agree; Every; Coherent; here; there; domain; pick; glue
    ; absurd; pick-left; _↦_; []; _∷_; _∈_)
  open Branch using (face; element)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.Nat using (_==_)

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  data Lit : Set where
    lo hi : ℕ → Lit

  lit : Lit → Face
  lit (lo i) = i =0
  lit (hi i) = i =1

  sat : Point → List Lit → Bool
  sat p [] = true
  sat p (l ∷ ls) = and (holds p (lit l)) (sat p ls)

  -- A clause's face is a non-empty conjunction.
  conj : Lit → List Lit → Face
  conj l [] = lit l
  conj l (m ∷ ms) = lit l ∧ᶠ conj m ms

  _++_ : {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  and-true : ∀ b → and b true ≡ b
  and-true true = refl
  and-true false = refl

  conj-sat : ∀ p l ls → holds p (conj l ls) ≡ sat p (l ∷ ls)
  conj-sat p l [] = sym (and-true (holds p (lit l)))
  conj-sat p l (m ∷ ms) with conj-sat p m ms
  ... | q rewrite q = refl

  and-assoc : ∀ a b c → and (and a b) c ≡ and a (and b c)
  and-assoc true b c = refl
  and-assoc false b c = refl

  sat-++ : ∀ p xs ys → sat p (xs ++ ys) ≡ and (sat p xs) (sat p ys)
  sat-++ p [] ys = refl
  sat-++ p (l ∷ ls) ys rewrite sat-++ p ls ys =
    sym (and-assoc (holds p (lit l)) (sat p ls) (sat p ys))

  and-left : ∀ a b → and a b ≡ true → a ≡ true
  and-left true b _ = refl
  and-left false b ()

  and-right : ∀ a b → and a b ≡ true → b ≡ true
  and-right true b q = q
  and-right false b ()

  both : ∀ {a b} → a ≡ true → b ≡ true → and a b ≡ true
  both refl refl = refl

  -- Two literals clash when they put one variable at both ends.
  not : Bool → Bool
  not true = false
  not false = true

  clash : Lit → Lit → Bool
  clash (lo i) (hi j) = i == j
  clash (hi i) (lo j) = i == j
  clash _ _ = false

  clashes : Lit → List Lit → Bool
  clashes l [] = false
  clashes l (m ∷ ms) = or (clash l m) (clashes l ms)

  consistent : List Lit → Bool
  consistent [] = true
  consistent (l ∷ ls) = and (not (clashes l ls)) (consistent ls)

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound zero (suc n) ()
  ==-sound (suc m) zero ()
  ==-sound (suc m) (suc n) q with ==-sound m n q
  ... | refl = refl

  T-true : ∀ b → T b → b ≡ true
  T-true true _ = refl
  T-true false ()

  true-T : ∀ {b} → b ≡ true → T b
  true-T refl = tt

  ends-differ : ∀ q → is0 q ≡ true → is1 q ≡ true → Empty
  ends-differ at0 a ()
  ends-differ at1 () b
  ends-differ inside () b

  -- Literals that hold together do not clash.
  no-clash : ∀ p l m → holds p (lit l) ≡ true → holds p (lit m) ≡ true → clash l m ≡ false
  no-clash p (lo i) (lo j) a b = refl
  no-clash p (hi i) (hi j) a b = refl
  no-clash p (lo i) (hi j) a b with i == j in e
  ... | false = refl
  ... | true with ==-sound i j e
  ...   | refl = absurd (ends-differ (p i) a b)
  no-clash p (hi i) (lo j) a b with i == j in e
  ... | false = refl
  ... | true with ==-sound i j e
  ...   | refl = absurd (ends-differ (p i) b a)

  or-false : ∀ {a b} → a ≡ false → b ≡ false → or a b ≡ false
  or-false refl refl = refl

  no-clashes : ∀ p l ms → holds p (lit l) ≡ true → sat p ms ≡ true → clashes l ms ≡ false
  no-clashes p l [] _ _ = refl
  no-clashes p l (m ∷ ms) a s =
    or-false (no-clash p l m a (and-left _ _ s)) (no-clashes p l ms a (and-right _ _ s))

  not-false : ∀ {b} → b ≡ false → not b ≡ true
  not-false refl = refl

  -- A satisfiable conjunction is consistent, so skipping the inconsistent
  -- pairs skips only empty overlaps.
  sat-consistent : ∀ p σ → sat p σ ≡ true → consistent σ ≡ true
  sat-consistent p [] _ = refl
  sat-consistent p (l ∷ ls) s =
    both (not-false (no-clashes p l ls (and-left _ _ s) (and-right _ _ s)))
         (sat-consistent p ls (and-right _ _ s))

  ----------------------------------------------------------------------
  -- (a) Agreement on consistent pairs of clauses makes a system coherent

  record Clause (A : Set) : Set where
    constructor clause
    field
      first : Lit
      rest : List Lit
      body : Point → A

  open Clause using (first; rest; body)

  lits : {A : Set} → Clause A → List Lit
  lits c = first c ∷ rest c

  branch : {A : Set} → Clause A → Branch A
  branch c = conj (first c) (rest c) ↦ λ p _ → body c p

  branches : {A : Set} → List (Clause A) → List (Branch A)
  branches [] = []
  branches (c ∷ cs) = branch c ∷ branches cs

  -- The check: where the combined literals are consistent, the bodies are
  -- equal under them.
  Compatible : {A : Set} → Clause A → Clause A → Set
  Compatible c d = consistent (lits c ++ lits d) ≡ true →
    ∀ p → sat p (lits c ++ lits d) ≡ true → body c p ≡ body d p

  data EveryClause {A : Set} (P : Clause A → Set) : List (Clause A) → Set where
    [] : EveryClause P []
    _∷_ : ∀ {c cs} → P c → EveryClause P cs → EveryClause P (c ∷ cs)

  data Checked {A : Set} : List (Clause A) → Set where
    [] : Checked []
    _∷_ : ∀ {c cs} → EveryClause (Compatible c) cs → Checked cs → Checked (c ∷ cs)

  clause-sat : ∀ {A} (c : Clause A) p → T (holds p (face (branch c))) → sat p (lits c) ≡ true
  clause-sat c p x rewrite sym (conj-sat p (first c) (rest c)) = T-true _ x

  compatible-agree : ∀ {A} (c d : Clause A) → Compatible c d → Agree (branch c) (branch d)
  compatible-agree c d k p x y =
    k (sat-consistent p (lits c ++ lits d) s) p s
    where
    s : sat p (lits c ++ lits d) ≡ true
    s rewrite sat-++ p (lits c) (lits d) = both (clause-sat c p x) (clause-sat d p y)

  every-agree : ∀ {A} (c : Clause A) cs → EveryClause (Compatible c) cs →
                Every (Agree (branch c)) (branches cs)
  every-agree c [] [] = []
  every-agree c (d ∷ ds) (k ∷ ks) = compatible-agree c d k ∷ every-agree c ds ks

  checked-coherent : ∀ {A} {cs : List (Clause A)} → Checked cs → Coherent (branches cs)
  checked-coherent {cs = []} [] = []
  checked-coherent {cs = c ∷ cs} (ks ∷ rest) = every-agree c cs ks ∷ checked-coherent rest

  ----------------------------------------------------------------------
  -- (b) The primPOr chain equals glue

  -- Proofs of a face are unique.
  T-unique : ∀ {A : Set} d (g : T d → A) (y z : T d) → g y ≡ g z
  T-unique true g tt tt = refl
  T-unique false g ()

  pick-right : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) → c ≡ false →
    ∀ (z : T d) y → pick c d f g y ≡ g z
  pick-right false d f g refl z y = T-unique d g y z

  pick-agree : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) → (∀ x z → f x ≡ g z) →
    ∀ (z : T d) y → pick c d f g y ≡ g z
  pick-agree true d f g agree z y = agree tt z
  pick-agree false d f g agree z y = T-unique d g y z

  -- `primPOr φ ψ u v` at a point: u where φ holds, v elsewhere.
  por : {A : Set} (φ ψ : Face) → Partial φ A → Partial ψ A → Partial (φ ∨ᶠ ψ) A
  por φ ψ u v p = pick (holds p φ) (holds p ψ) (u p) (v p)

  -- The reductions of primPOr, read at a point: u if φ = i1, v if φ = i0,
  -- u if ψ = i0, and v if ψ = i1 when u and v agree there.
  por-φ1 : ∀ {A} φ ψ (u : Partial φ A) v p (x : T (holds p φ)) y → por φ ψ u v p y ≡ u p x
  por-φ1 φ ψ u v p x y = pick-left (holds p φ) (holds p ψ) (u p) (v p) x y

  por-φ0 : ∀ {A} φ ψ (u : Partial φ A) v p → holds p φ ≡ false →
           ∀ (z : T (holds p ψ)) y → por φ ψ u v p y ≡ v p z
  por-φ0 φ ψ u v p f z y = pick-right (holds p φ) (holds p ψ) (u p) (v p) f z y

  -- Observe the selected partial element at the same point.
  project-φ1 : ∀ {A B : Set} (project : A → B) φ ψ (u : Partial φ A) v p
               (x : T (holds p φ)) y → project (por φ ψ u v p y) ≡ project (u p x)
  project-φ1 project φ ψ u v p x y rewrite por-φ1 φ ψ u v p x y = refl

  project-φ0 : ∀ {A B : Set} (project : A → B) φ ψ (u : Partial φ A) v p →
               holds p φ ≡ false → ∀ (z : T (holds p ψ)) y →
               project (por φ ψ u v p y) ≡ project (v p z)
  project-φ0 project φ ψ u v p f z y rewrite por-φ0 φ ψ u v p f z y = refl

  only-left : ∀ a b → b ≡ false → T (or a b) → T a
  only-left true b _ _ = tt
  only-left false b refl ()

  por-ψ0 : ∀ {A} φ ψ (u : Partial φ A) v p (f : holds p ψ ≡ false)
           (y : T (holds p (φ ∨ᶠ ψ))) →
           por φ ψ u v p y ≡ u p (only-left (holds p φ) (holds p ψ) f y)
  por-ψ0 φ ψ u v p f y = por-φ1 φ ψ u v p (only-left (holds p φ) (holds p ψ) f y) y

  por-ψ1 : ∀ {A} φ ψ (u : Partial φ A) (v : Partial ψ A) p →
           (∀ x z → u p x ≡ v p z) → ∀ (z : T (holds p ψ)) y → por φ ψ u v p y ≡ v p z
  por-ψ1 φ ψ u v p agree z y = pick-agree (holds p φ) (holds p ψ) (u p) (v p) agree z y

  -- The chain's face is the disjunction of its clauses' faces.
  disj : {A : Set} → Branch A → List (Branch A) → Face
  disj b [] = face b
  disj b (c ∷ cs) = face b ∨ᶠ disj c cs

  chain : {A : Set} (b : Branch A) (bs : List (Branch A)) → Partial (disj b bs) A
  chain b [] = element b
  chain b (c ∷ cs) = por (face b) (disj c cs) (element b) (chain c cs)

  pick-last : {A : Set} (c : Bool) (f : T c → A) (g : T false → A) (y : T c) (y′ : T (or c false)) →
    f y ≡ pick c false f g y′
  pick-last true f g y y′ = refl
  pick-last false f g () y′

  pick-cong : {A : Set} (c d d′ : Bool) (f : T c → A) (g : T d → A) (g′ : T d′ → A) →
    (∀ z z′ → g z ≡ g′ z′) → ∀ y y′ → pick c d f g y ≡ pick c d′ f g′ y′
  pick-cong true d d′ f g g′ _ y y′ = refl
  pick-cong false d d′ f g g′ same y y′ = same y y′

  chain-glue : ∀ {A} (b : Branch A) bs p (y : T (holds p (disj b bs))) (y′ : T (holds p (domain (b ∷ bs)))) →
               chain b bs p y ≡ glue (b ∷ bs) p y′
  chain-glue b [] p y y′ = pick-last (holds p (face b)) (element b p) (glue [] p) y y′
  chain-glue b (c ∷ cs) p y y′ =
    pick-cong (holds p (face b)) (holds p (disj c cs)) (holds p (domain (c ∷ cs)))
      (element b p) (chain c cs p) (glue (c ∷ cs) p) (chain-glue c cs p) y y′

  ----------------------------------------------------------------------
  -- (c) Face-wise comparison of primPOr

  -- The disjunctive normal form of a face: a list of conjunctions of
  -- literals. Its atoms are literals on variables, so it is exact.
  prefix : List Lit → List (List Lit) → List (List Lit)
  prefix σ [] = []
  prefix σ (τ ∷ τs) = (σ ++ τ) ∷ prefix σ τs

  products : List (List Lit) → List (List Lit) → List (List Lit)
  products [] τs = []
  products (σ ∷ σs) τs = prefix σ τs ++ products σs τs

  dnf : Face → List (List Lit)
  dnf (i =0) = (lo i ∷ []) ∷ []
  dnf (i =1) = (hi i ∷ []) ∷ []
  dnf never = []
  dnf (φ ∧ᶠ ψ) = products (dnf φ) (dnf ψ)
  dnf (φ ∨ᶠ ψ) = dnf φ ++ dnf ψ

  data _∈ˡ_ (σ : List Lit) : List (List Lit) → Set where
    here : ∀ {σs} → σ ∈ˡ (σ ∷ σs)
    there : ∀ {τ σs} → σ ∈ˡ σs → σ ∈ˡ (τ ∷ σs)

  -- Some conjunction of the list holds at p.
  record Witness (p : Point) (σs : List (List Lit)) : Set where
    constructor witness
    field
      σ : List Lit
      member : σ ∈ˡ σs
      holds-at : sat p σ ≡ true

  ∈-left : ∀ {σ} σs {τs} → σ ∈ˡ σs → σ ∈ˡ (σs ++ τs)
  ∈-left (_ ∷ σs) here = here
  ∈-left (_ ∷ σs) (there m) = there (∈-left σs m)

  ∈-right : ∀ {σ} σs {τs} → σ ∈ˡ τs → σ ∈ˡ (σs ++ τs)
  ∈-right [] m = m
  ∈-right (_ ∷ σs) m = there (∈-right σs m)

  data Either (A B : Set) : Set where
    left : A → Either A B
    right : B → Either A B

  ∈-split : ∀ {σ} σs {τs} → σ ∈ˡ (σs ++ τs) → Either (σ ∈ˡ σs) (σ ∈ˡ τs)
  ∈-split [] m = right m
  ∈-split (_ ∷ σs) here = left here
  ∈-split (_ ∷ σs) (there m) with ∈-split σs m
  ... | left n = left (there n)
  ... | right n = right n

  witness-left : ∀ {p} σs {τs} → Witness p σs → Witness p (σs ++ τs)
  witness-left σs (witness σ m s) = witness σ (∈-left σs m) s

  witness-right : ∀ {p} σs {τs} → Witness p τs → Witness p (σs ++ τs)
  witness-right σs (witness σ m s) = witness σ (∈-right σs m) s

  witness-prefix : ∀ {p σ} τs → sat p σ ≡ true → Witness p τs → Witness p (prefix σ τs)
  witness-prefix {p} {σ} (τ ∷ τs) s (witness τ here t) =
    witness (σ ++ τ) here (trans (sat-++ p σ τ) (both s t))
  witness-prefix (_ ∷ τs) s (witness τ (there m) t) with witness-prefix τs s (witness τ m t)
  ... | witness υ n u = witness υ (there n) u

  witness-products : ∀ {p} σs τs → Witness p σs → Witness p τs → Witness p (products σs τs)
  witness-products (σ ∷ σs) τs (witness σ here s) w = witness-left (prefix σ τs) (witness-prefix τs s w)
  witness-products (σ ∷ σs) τs (witness υ (there m) s) w =
    witness-right (prefix σ τs) (witness-products σs τs (witness υ m s) w)

  -- What a conjunction of a product is made of.
  record Halves (p : Point) (σs τs : List (List Lit)) : Set where
    constructor halves
    field
      first-half : Witness p σs
      second-half : Witness p τs

  prefix-halves : ∀ {p σ υ} τs → υ ∈ˡ prefix σ τs → sat p υ ≡ true →
                  (sat p σ ≡ true) × Witness p τs
  prefix-halves {p} {σ} (τ ∷ τs) here s rewrite sat-++ p σ τ =
    and-left _ _ s , witness τ here (and-right _ _ s)
  prefix-halves (τ ∷ τs) (there m) s with prefix-halves τs m s
  ... | a , witness υ n t = a , witness υ (there n) t

  product-halves : ∀ {p υ} σs τs → υ ∈ˡ products σs τs → sat p υ ≡ true → Halves p σs τs
  product-halves (σ ∷ σs) τs m s with ∈-split (prefix σ τs) m
  ... | left n with prefix-halves τs n s
  ...   | a , w = halves (witness σ here a) w
  product-halves (σ ∷ σs) τs m s | right n with product-halves σs τs n s
  ...   | halves (witness υ k a) w = halves (witness υ (there k) a) w

  or-either : ∀ a b → or a b ≡ true → Either (a ≡ true) (b ≡ true)
  or-either true b _ = left refl
  or-either false b q = right q

  or-left : ∀ {a} b → a ≡ true → or a b ≡ true
  or-left b refl = refl

  or-right : ∀ a {b} → b ≡ true → or a b ≡ true
  or-right true _ = refl
  or-right false q = q

  dnf-complete : ∀ φ p → holds p φ ≡ true → Witness p (dnf φ)
  dnf-complete (i =0) p q = witness (lo i ∷ []) here (trans (and-true _) q)
  dnf-complete (i =1) p q = witness (hi i ∷ []) here (trans (and-true _) q)
  dnf-complete never p ()
  dnf-complete (φ ∧ᶠ ψ) p q =
    witness-products (dnf φ) (dnf ψ)
      (dnf-complete φ p (and-left _ _ q)) (dnf-complete ψ p (and-right _ _ q))
  dnf-complete (φ ∨ᶠ ψ) p q with or-either (holds p φ) (holds p ψ) q
  ... | left a = witness-left (dnf φ) (dnf-complete φ p a)
  ... | right b = witness-right (dnf φ) (dnf-complete ψ p b)

  dnf-sound : ∀ φ p {σ} → σ ∈ˡ dnf φ → sat p σ ≡ true → holds p φ ≡ true
  dnf-sound (i =0) p here s = trans (sym (and-true _)) s
  dnf-sound (i =0) p (there ()) s
  dnf-sound (i =1) p here s = trans (sym (and-true _)) s
  dnf-sound (i =1) p (there ()) s
  dnf-sound never p () s
  dnf-sound (φ ∧ᶠ ψ) p m s with product-halves (dnf φ) (dnf ψ) m s
  ... | halves (witness _ a x) (witness _ b y) = both (dnf-sound φ p a x) (dnf-sound ψ p b y)
  dnf-sound (φ ∨ᶠ ψ) p m s with ∈-split (dnf φ) m
  ... | left a = or-left (holds p ψ) (dnf-sound φ p a s)
  ... | right b = or-right (holds p φ) (dnf-sound ψ p b s)

  -- Equality of partial elements on φ ∨ ψ.
  SameOn : {A : Set} (φ : Face) → Partial φ A → Partial φ A → Set
  SameOn φ w w′ = ∀ p (y : T (holds p φ)) → w p y ≡ w′ p y

  -- The comparison: for each consistent conjunction σ of φ's normal form,
  -- w and u agree under σ; then the same for ψ and v. Proofs of a face
  -- are unique, so quantifying over them is applying to the canonical one.
  Side : {A : Set} (φ ψ χ : Face) → Partial (φ ∨ᶠ ψ) A → Partial χ A → Set
  Side φ ψ χ w s = ∀ σ → σ ∈ˡ dnf χ → consistent σ ≡ true → ∀ p → sat p σ ≡ true →
    ∀ (x : T (holds p χ)) (y : T (holds p (φ ∨ᶠ ψ))) → w p y ≡ s p x

  Facewise : {A : Set} (φ ψ : Face) → Partial φ A → Partial ψ A → Partial (φ ∨ᶠ ψ) A → Set
  Facewise φ ψ u v w = Side φ ψ φ w u × Side φ ψ ψ w v

  facewise-sound : ∀ {A} φ ψ (u : Partial φ A) v w → Facewise φ ψ u v w →
                   SameOn (φ ∨ᶠ ψ) (por φ ψ u v) w
  facewise-sound φ ψ u v w (on-φ , on-ψ) p y = by-cases (holds p φ) refl
    where
    right-holds : ∀ a b → a ≡ false → or a b ≡ true → b ≡ true
    right-holds false b refl q = q

    by-cases : ∀ c → holds p φ ≡ c → por φ ψ u v p y ≡ w p y
    by-cases true e with dnf-complete φ p e
    ... | witness σ m s =
      trans (por-φ1 φ ψ u v p (true-T e) y)
        (sym (on-φ σ m (sat-consistent p σ s) p s (true-T e) y))
    by-cases false e with right-holds (holds p φ) (holds p ψ) e (T-true _ y)
    ... | r with dnf-complete ψ p r
    ...   | witness σ m s =
      trans (por-φ0 φ ψ u v p e (true-T r) y)
        (sym (on-ψ σ m (sat-consistent p σ s) p s (true-T r) y))

  -- u and v agree where both faces hold.
  AgreeOn : {A : Set} (φ ψ : Face) → Partial φ A → Partial ψ A → Set
  AgreeOn φ ψ u v = ∀ p (x : T (holds p φ)) (z : T (holds p ψ)) → u p x ≡ v p z

  facewise-complete : ∀ {A} φ ψ (u : Partial φ A) v w → AgreeOn φ ψ u v →
                      SameOn (φ ∨ᶠ ψ) (por φ ψ u v) w → Facewise φ ψ u v w
  facewise-complete φ ψ u v w agree same =
    (λ σ m _ p s x y → trans (sym (same p y)) (por-φ1 φ ψ u v p x y)) ,
    (λ σ m _ p s z y → trans (sym (same p y)) (por-ψ1 φ ψ u v p (agree p) z y))
