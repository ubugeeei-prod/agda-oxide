{-# OPTIONS --safe --without-K #-}

module clauses_proof_elimination where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import clauses_refinement using (_++_; size; _⟨_⟩; fields-first; earlier-shifted; size-++; no-fields)
open import clauses_reachable_rows using (module NestedOwner)

private
  variable
    A : Set

------------------------------------------------------------------------
-- A set-truncation square binds two interval variables. Restricting one
-- leaves the other available to the path and the clause body.
module SquareSplit where
  data I : Set where
    i0 i1 : I
    neutral : ℕ → I

  record Boundary (V : Set) : Set where
    constructor sides
    field
      x y : V
      p q : I → V
      p0 : p i0 ≡ x
      p1 : p i1 ≡ y
      q0 : q i0 ≡ x
      q1 : q i1 ≡ y

  open Boundary using (x; y; p; q; p0; p1; q0; q1)

  -- Reduce the first path application before the second. When neither
  -- coordinate is fixed the interior value is arbitrary.
  squash : Boundary A → (ℕ → ℕ → A) → I → I → A
  squash b fill i0 j = p b j
  squash b fill i1 j = q b j
  squash b fill (neutral i) i0 = x b
  squash b fill (neutral i) i1 = y b
  squash b fill (neutral i) (neutral j) = fill i j

  data Face : Set where
    fix-i0 fix-i1 fix-j0 fix-j1 : Face

  restrict : (I → I → A) → Face → I → A
  restrict body fix-i0 j = body i0 j
  restrict body fix-i1 j = body i1 j
  restrict body fix-j0 i = body i i0
  restrict body fix-j1 i = body i i1

  argument : Boundary A → Face → I → A
  argument b fix-i0 j = p b j
  argument b fix-i1 j = q b j
  argument b fix-j0 i = x b
  argument b fix-j1 i = y b

  -- At a corner either restriction gives the same owner argument.
  face-value : ∀ (b : Boundary A) fill f t →
    restrict (squash b fill) f t ≡ argument b f t
  face-value b fill fix-i0 j = refl
  face-value b fill fix-i1 j = refl
  face-value b fill fix-j0 i0 = p0 b
  face-value b fill fix-j0 i1 = q0 b
  face-value b fill fix-j0 (neutral i) = refl
  face-value b fill fix-j1 i0 = p1 b
  face-value b fill fix-j1 i1 = q1 b
  face-value b fill fix-j1 (neutral i) = refl

  module Branch {V W : Set} (b : Boundary V) (call : V → W) (body : I → I → W) where
    -- These are the four obligations generated before checking the body.
    Checked : Set
    Checked = ∀ f t → restrict body f t ≡ call (argument b f t)

    Preserves : Set
    Preserves = ∀ fill f t → restrict body f t ≡ call (restrict (squash b fill) f t)

    sound : Checked → Preserves
    sound ok fill f t rewrite face-value b fill f t = ok f t

    complete : Preserves → Checked
    complete ok f t with ok (λ _ _ → x b) f t
    ... | eq rewrite face-value b (λ _ _ → x b) f t = eq

  -- The recursor fills a square between the images of p and q.
  -- Any choice of interior for that square meets the obligations.
  module Recursor {V W : Set} (b : Boundary V) (call : V → W) where
    cong : ∀ {u v} → u ≡ v → call u ≡ call v
    cong refl = refl

    image : Boundary W
    image = sides (call (x b)) (call (y b))
      (λ j → call (p b j)) (λ j → call (q b j))
      (cong (p0 b)) (cong (p1 b)) (cong (q0 b)) (cong (q1 b))

    checked : ∀ fill → Branch.Checked b call (squash image fill)
    checked fill fix-i0 j = face-value image fill fix-i0 j
    checked fill fix-i1 j = face-value image fill fix-i1 j
    checked fill fix-j0 i = face-value image fill fix-j0 i
    checked fill fix-j1 i = face-value image fill fix-j1 i

    preserves : ∀ fill → Branch.Preserves b call (squash image fill)
    preserves fill = Branch.sound b call (squash image fill) (checked fill)

  -- Substituting the face argument in the exposed slot reconstructs
  -- the call on the reduced square. Neither interval is an owner slot.
  module Calls (V : Set) where
    open NestedOwner V using (prefix; owner; Selects; reverse-onto; substitute; endpoint;
                              correct; skip; extend; expose)

    face-call : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
      ∀ (b : Boundary V) fill f t path →
      owner (substitute (argument b f t) (path ∷ ρ)) free (size ρ ∷ exposed) ≡
        just (reverse-onto xs (restrict (squash b fill) f t ∷ []))
    face-call {free = free} {exposed} selected b fill f t path
      rewrite face-value b fill f t =
      endpoint {free = free} {exposed} selected path (argument b f t) []

    -- A nested square refines a field of the exposed argument. On
    -- each face pass the rebuilt constructor to the owner, skipping
    -- the field itself and all other bindings introduced by the split.
    field-call : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
      ∀ (wrap : V → V) (b : Boundary V) fill f t fields →
      owner (fields ++ argument b f t ∷ wrap (argument b f t) ∷ ρ)
            free (size ρ ∷ exposed) ≡
        just (reverse-onto xs (wrap (restrict (squash b fill) f t) ∷ []))
    field-call selected wrap b fill f t fields
      rewrite face-value b fill f t =
      correct (skip fields (extend (argument b f t)
        (expose (wrap (argument b f t)) selected))) []

  module CornersOnly where
    -- Both paths run from 0 to 1, with different values in the interior.
    edge : ℕ → I → ℕ
    edge n i0 = 0
    edge n i1 = 1
    edge n (neutral _) = n

    square : Boundary ℕ
    square = sides 0 1 (edge 2) (edge 3) refl refl refl refl

    -- With the identity owner, always taking q j misses the i0 face.
    wrong : I → I → ℕ
    wrong i j = q square j

    data End : I → Set where
      low : End i0
      high : End i1

    corners : ∀ f t → End t → restrict wrong f t ≡ argument square f t
    corners fix-i0 i0 low = refl
    corners fix-i0 i1 high = refl
    corners fix-i1 t _ = refl
    corners fix-j0 t _ = refl
    corners fix-j1 t _ = refl

    data Empty : Set where

    distinct : 3 ≡ 2 → Empty
    distinct ()

    fails : Branch.Checked square (λ u → u) wrong → Empty
    fails ok = distinct (ok fix-i0 (neutral 0))

-- Coverage, the order of splits, and the refinement of types are covered by
-- the executable cases; this proves only that slots are addressed correctly.

module DependentCoverage where
  data Fin : ℕ → Set where
    fzero : {n : ℕ} → Fin (suc n)
    fsuc : {n : ℕ} → Fin n → Fin (suc n)

  rank : {n : ℕ} → Fin n → ℕ
  rank fzero = zero
  rank (fsuc i) = suc (rank i)

  -- Only fzero needs to inspect the predecessor of the index.
  -- The fsuc equation must compute even when that predecessor is open.
  last-rank : {n : ℕ} → Fin n → ℕ
  last-rank {suc zero} fzero = zero
  last-rank {suc (suc n)} fzero = suc n
  last-rank (fsuc i) = suc (last-rank i)

  last-rank-step : ∀ {n} (i : Fin n) → last-rank (fsuc i) ≡ suc (last-rank i)
  last-rank-step i = refl

  -- Splitting i in the n = zero branch makes its fsuc field or the final
  -- argument empty.
  covered : (n : ℕ) → (i : Fin (suc n)) → Fin (rank i) → ℕ
  covered (suc n) (fsuc i) j = suc zero

  covered-value : covered (suc zero) (fsuc fzero) fzero ≡ suc zero
  covered-value = refl

  data _≤_ : ℕ → ℕ → Set where
    z≤n : {n : ℕ} → zero ≤ n
    s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n

  -- The constructor index makes m a successor, so a proof of m ≤ zero
  -- cannot appear in the n = zero branch.
  weaken : {m n : ℕ} → Fin m → .(m ≤ n) → Fin n
  weaken {n = suc n} fzero _ = fzero
  weaken {n = suc n} (fsuc i) _ = fzero

  weaken-value : rank (weaken {m = 1} {n = 1} fzero (s≤s z≤n)) ≡ zero
  weaken-value = refl
