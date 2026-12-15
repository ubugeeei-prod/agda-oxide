{-# OPTIONS --safe --without-K #-}

module eval_faces where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)

-- Face constraints of `--cubical`. A point of the cube places each
-- interval variable at 0, at 1, or strictly inside. A face formula built
-- from `i = 0`, `i = 1`, ∧ and ∨ holds at some points. A partial element
-- on a face gives a value at each point where it holds. A system of
-- partial elements glues into one element on the disjunction of its
-- faces exactly when its branches agree where their faces overlap.
module FaceSystems where
  open import Agda.Builtin.Unit using (⊤; tt)

  data Empty : Set where

  data Position : Set where
    at0 at1 inside : Position

  Point : Set
  Point = ℕ → Position

  data Face : Set where
    _=0 _=1 : ℕ → Face
    never : Face
    _∧ᶠ_ _∨ᶠ_ : Face → Face → Face

  and or : Bool → Bool → Bool
  and true b = b
  and false _ = false
  or true _ = true
  or false b = b

  is0 is1 : Position → Bool
  is0 at0 = true
  is0 _ = false
  is1 at1 = true
  is1 _ = false

  holds : Point → Face → Bool
  holds p (i =0) = is0 (p i)
  holds p (i =1) = is1 (p i)
  holds p never = false
  holds p (φ ∧ᶠ ψ) = and (holds p φ) (holds p ψ)
  holds p (φ ∨ᶠ ψ) = or (holds p φ) (holds p ψ)

  -- Evidence that a formula holds. Any two proofs are equal by eta, as
  -- with IsOne.
  T : Bool → Set
  T true = ⊤
  T false = Empty

  Partial : Face → Set → Set
  Partial φ A = (p : Point) → T (holds p φ) → A

  record Branch (A : Set) : Set where
    constructor _↦_
    field
      face : Face
      element : Partial face A

  open Branch using (face; element)

  -- Two branches agree where both faces hold.
  Agree : {A : Set} → Branch A → Branch A → Set
  Agree b c = ∀ p (x : T (holds p (face b))) (y : T (holds p (face c))) → element b p x ≡ element c p y

  data Every {A : Set} (P : Branch A → Set) : List (Branch A) → Set where
    [] : Every P []
    _∷_ : ∀ {b bs} → P b → Every P bs → Every P (b ∷ bs)

  -- Every pair of branches agrees on its overlap.
  data Coherent {A : Set} : List (Branch A) → Set where
    [] : Coherent []
    _∷_ : ∀ {b bs} → Every (Agree b) bs → Coherent bs → Coherent (b ∷ bs)

  data _∈_ {A : Set} (b : Branch A) : List (Branch A) → Set where
    here : ∀ {bs} → b ∈ (b ∷ bs)
    there : ∀ {c bs} → b ∈ bs → b ∈ (c ∷ bs)

  domain : {A : Set} → List (Branch A) → Face
  domain [] = never
  domain (b ∷ bs) = face b ∨ᶠ domain bs

  pick : {A : Set} (c d : Bool) → (T c → A) → (T d → A) → T (or c d) → A
  pick true _ f _ _ = f tt
  pick false _ _ g y = g y

  -- The element on the disjunction: the first branch whose face holds.
  glue : {A : Set} (bs : List (Branch A)) → Partial (domain bs) A
  glue [] _ ()
  glue (b ∷ bs) p = pick (holds p (face b)) (holds p (domain bs)) (element b p) (glue bs p)

  absurd : {B : Set} → Empty → B
  absurd ()

  pick-left : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) (x : T c) (y : T (or c d)) →
    pick c d f g y ≡ f x
  pick-left true _ _ _ _ _ = refl
  pick-left false _ _ _ () _

  pick-cases : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) (y : T (or c d)) {r : A} →
    (∀ t → f t ≡ r) → (∀ z → g z ≡ r) → pick c d f g y ≡ r
  pick-cases true _ _ _ _ left _ = left tt
  pick-cases false _ _ _ y _ right = right y

  lookup-agree : {A : Set} {b c : Branch A} {bs : List (Branch A)} → Every (Agree c) bs → b ∈ bs → Agree c b
  lookup-agree (a ∷ _) here = a
  lookup-agree {c = c} (_ ∷ as) (there m) = lookup-agree {c = c} as m

  -- A coherent system glues to an element that restricts to each branch
  -- on its own face.
  restricts : {A : Set} {bs : List (Branch A)} {b : Branch A} → Coherent bs → b ∈ bs →
    ∀ p (x : T (holds p (face b))) (y : T (holds p (domain bs))) → glue bs p y ≡ element b p x
  restricts {b = b} _ here p x y = pick-left (holds p (face b)) _ (element b p) _ x y
  restricts {bs = c ∷ bs} {b} (agree ∷ coherent) (there m) p x y =
    pick-cases (holds p (face c)) (holds p (domain bs)) (element c p) (glue bs p) y
      (λ t → lookup-agree {c = c} agree m p t x)
      (λ z → restricts coherent m p x z)

  -- Branches on disjoint faces always agree.
  Disjoint : Face → Face → Set
  Disjoint φ ψ = ∀ p → T (holds p φ) → T (holds p ψ) → Empty

  disjoint-agree : {A : Set} (b c : Branch A) → Disjoint (face b) (face c) → Agree b c
  disjoint-agree _ _ apart p x y = absurd (apart p x y)

  ends-apart : ∀ i → Disjoint (i =0) (i =1)
  ends-apart i p x y with p i
  ends-apart i p x () | at0
  ends-apart i p () y | at1
  ends-apart i p () y | inside

  -- The boundary of a path from a to b is the system [i = 0 ↦ a, i = 1 ↦ b].
  -- It is coherent for every a and b.
  boundary : {A : Set} → ℕ → A → A → List (Branch A)
  boundary i a b = ((i =0) ↦ λ _ _ → a) ∷ ((i =1) ↦ λ _ _ → b) ∷ []

  boundary-coherent : {A : Set} (i : ℕ) (a b : A) → Coherent (boundary i a b)
  boundary-coherent i a b =
    (disjoint-agree ((i =0) ↦ λ _ _ → a) ((i =1) ↦ λ _ _ → b) (ends-apart i) ∷ []) ∷ ([] ∷ [])

  -- A path with its endpoints. A neutral path applied to an endpoint
  -- reduces to that endpoint, and a path lambda is checked against them.
  record Path {A : Set} (a b : A) : Set where
    field
      at : Position → A
      left : at at0 ≡ a
      right : at at1 ≡ b

  -- Both reductions agree: on the boundary of i, applying the path is
  -- the glued boundary system.
  path-boundary : {A : Set} {a b : A} (path : Path a b) (i : ℕ) (p : Point)
    (y : T (holds p (domain (boundary i a b)))) → glue (boundary i a b) p y ≡ Path.at path (p i)
  path-boundary {a = a} {b} path i p y = go (p i) y
    where
      flip : ∀ {B : Set} {x z : B} → x ≡ z → z ≡ x
      flip refl = refl

      go : (q : Position) (y : T (or (is0 q) (or (is1 q) false))) →
        pick (is0 q) (or (is1 q) false) (λ _ → a) (pick (is1 q) false (λ _ → b) (glue [] p)) y ≡
          Path.at path q
      go at0 _ = flip (Path.left path)
      go at1 _ = flip (Path.right path)
      go inside ()

  -- [i = 1 ↦ true, j = 1 ↦ false] disagrees at i = j = 1, where the
  -- glued element can match only one branch.
  corner : List (Branch Bool)
  corner = ((0 =1) ↦ λ _ _ → true) ∷ ((1 =1) ↦ λ _ _ → false) ∷ []

  both-one : Point
  both-one _ = at1

  corner-first : glue corner both-one tt ≡ true
  corner-first = refl

  true≢false : true ≡ false → Empty
  true≢false ()

  corner-incoherent : Coherent corner → Empty
  corner-incoherent ((agree ∷ []) ∷ _) = true≢false (agree both-one tt tt)
