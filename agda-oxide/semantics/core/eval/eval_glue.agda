{-# OPTIONS --safe --without-K #-}

module eval_glue where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (sym)
open import eval_faces using (module FaceSystems)
open import eval_clauses using (module FaceClauses)

----------------------------------------------------------------------
-- primFaceForall: `∀ i. φ` over faces in disjunctive normal form, as
-- Agda 2.8.0's primFaceForall' computes it (Primitive/Cubical.hs): keep
-- the conjunctions that do not mention i. A face is a list of
-- conjunctions of the literals `i = 0` and `i = 1`, over the vertex model
-- of `FaceSystems`, where i is at 0, at 1, or strictly inside. Proves:
--
-- * `forall-free`, `forall-independent`: `∀ i. φ` does not mention i, so
--   moving i does not change whether it holds.
-- * `forall-sound`: where `∀ i. φ` holds, φ holds at every position of i,
--   and so at both endpoints.
-- * `forall-keeps`: every conjunction of φ that does not mention i is a
--   conjunction of `∀ i. φ`.
-- * `forall-complete`: where φ holds with i strictly inside, `∀ i. φ`
--   holds. With `forall-sound`, `∀ i. φ` holds exactly where φ holds at
--   every position of i.
-- * `ends-not-forall`: `(i = 0) ∨ (i = 1)` holds at both endpoints of i
--   while `∀ i` of it is the empty face, so holding at both endpoints is
--   weaker than `∀ i. φ`.
--
-- A specification proof about the rule, not about eval.ml.
module FaceForall where
  open FaceSystems using (Position; at0; at1; inside; Point; is0; is1; and; or)
  open FaceClauses using (Lit; lo; hi; sat; trans)
  open import Agda.Builtin.Nat using (_==_)

  Faces : Set
  Faces = List (List Lit)

  holds : Point → Faces → Bool
  holds p [] = false
  holds p (c ∷ cs) = or (sat p c) (holds p cs)

  var : Lit → ℕ
  var (lo i) = i
  var (hi i) = i

  mentions : ℕ → List Lit → Bool
  mentions i [] = false
  mentions i (l ∷ ls) = or (var l == i) (mentions i ls)

  not : Bool → Bool
  not true = false
  not false = true

  keep : Bool → List Lit → Faces → Faces
  keep true c cs = c ∷ cs
  keep false _ cs = cs

  face-forall : ℕ → Faces → Faces
  face-forall i [] = []
  face-forall i (c ∷ cs) = keep (not (mentions i c)) c (face-forall i cs)

  -- The point p with i moved to q.
  choose : Bool → Position → Position → Position
  choose true q _ = q
  choose false _ r = r

  set : Point → ℕ → Position → Point
  set p i q j = choose (j == i) q (p j)

  -- Boolean lemmas.
  or-false-left : ∀ a b → or a b ≡ false → a ≡ false
  or-false-left false b _ = refl
  or-false-left true b ()

  or-false-right : ∀ a b → or a b ≡ false → b ≡ false
  or-false-right false b e = e
  or-false-right true b ()

  or-false : ∀ {a b} → a ≡ false → b ≡ false → or a b ≡ false
  or-false refl refl = refl

  or-left : ∀ {a} b → a ≡ true → or a b ≡ true
  or-left b refl = refl

  or-right : ∀ a {b} → b ≡ true → or a b ≡ true
  or-right true _ = refl
  or-right false e = e

  or-cases : ∀ a b {R : Set} → or a b ≡ true → (a ≡ true → R) → (b ≡ true → R) → R
  or-cases true b _ left _ = left refl
  or-cases false b e _ right = right e

  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl

  -- A literal on another variable does not see i move.
  choose-other : ∀ (f : Position → Bool) b q r → b ≡ false → f (choose b q r) ≡ f r
  choose-other f false q r _ = refl
  choose-other f true q r ()

  lit-other : ∀ p i q l → (var l == i) ≡ false →
    sat (set p i q) (l ∷ []) ≡ sat p (l ∷ [])
  lit-other p i q (lo j) e =
    cong₂ and (choose-other is0 (j == i) q (p j) e) refl
  lit-other p i q (hi j) e =
    cong₂ and (choose-other is1 (j == i) q (p j) e) refl

  -- `sat p (l ∷ ls)` is `and` of the literal and the rest.
  sat-cons : ∀ p l ls → sat p (l ∷ ls) ≡ and (sat p (l ∷ [])) (sat p ls)
  sat-cons p (lo j) ls with is0 (p j)
  ... | true = refl
  ... | false = refl
  sat-cons p (hi j) ls with is1 (p j)
  ... | true = refl
  ... | false = refl

  sat-free : ∀ p i q c → mentions i c ≡ false → sat (set p i q) c ≡ sat p c
  sat-free p i q [] _ = refl
  sat-free p i q (l ∷ ls) e =
    trans (sat-cons (set p i q) l ls)
      (trans
        (cong₂ and
          (lit-other p i q l (or-false-left (var l == i) (mentions i ls) e))
          (sat-free p i q ls (or-false-right (var l == i) (mentions i ls) e)))
        (sym (sat-cons p l ls)))

  data Each (P : List Lit → Set) : Faces → Set where
    [] : Each P []
    _∷_ : ∀ {c cs} → P c → Each P cs → Each P (c ∷ cs)

  Free : ℕ → List Lit → Set
  Free i c = mentions i c ≡ false

  free-step : ∀ i c cs (m : Bool) → mentions i c ≡ m → Each (Free i) cs →
    Each (Free i) (keep (not m) c cs)
  free-step i c cs true _ rest = rest
  free-step i c cs false e rest = e ∷ rest

  forall-free : ∀ i φ → Each (Free i) (face-forall i φ)
  forall-free i [] = []
  forall-free i (c ∷ cs) = free-step i c (face-forall i cs) (mentions i c) refl (forall-free i cs)

  free-holds : ∀ p i q cs → Each (Free i) cs → holds (set p i q) cs ≡ holds p cs
  free-holds p i q [] [] = refl
  free-holds p i q (c ∷ cs) (e ∷ rest) =
    cong₂ or (sat-free p i q c e) (free-holds p i q cs rest)

  forall-independent : ∀ p i q φ → holds (set p i q) (face-forall i φ) ≡ holds p (face-forall i φ)
  forall-independent p i q φ = free-holds p i q (face-forall i φ) (forall-free i φ)

  -- Soundness.
  sound-step : ∀ p i q c cs (m : Bool) → mentions i c ≡ m →
    (holds p (face-forall i cs) ≡ true → holds (set p i q) cs ≡ true) →
    holds p (keep (not m) c (face-forall i cs)) ≡ true → holds (set p i q) (c ∷ cs) ≡ true
  sound-step p i q c cs true _ rest h = or-right (sat (set p i q) c) (rest h)
  sound-step p i q c cs false e rest h =
    or-cases (sat p c) (holds p (face-forall i cs)) h
      (λ s → or-left (holds (set p i q) cs) (trans (sat-free p i q c e) s))
      (λ r → or-right (sat (set p i q) c) (rest r))

  forall-sound : ∀ p i q φ → holds p (face-forall i φ) ≡ true → holds (set p i q) φ ≡ true
  forall-sound p i q [] ()
  forall-sound p i q (c ∷ cs) h =
    sound-step p i q c cs (mentions i c) refl (forall-sound p i q cs) h

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  forall-ends : ∀ p i φ → holds p (face-forall i φ) ≡ true →
    (holds (set p i at0) φ ≡ true) × (holds (set p i at1) φ ≡ true)
  forall-ends p i φ h = forall-sound p i at0 φ h , forall-sound p i at1 φ h

  -- Every conjunction that does not mention i is kept.
  data _∈_ (c : List Lit) : Faces → Set where
    here : ∀ {cs} → c ∈ (c ∷ cs)
    there : ∀ {d cs} → c ∈ cs → c ∈ (d ∷ cs)

  keep-here : ∀ c cs (m : Bool) → m ≡ false → c ∈ keep (not m) c cs
  keep-here c cs false _ = here
  keep-here c cs true ()

  keep-there : ∀ {c} d cs (b : Bool) → c ∈ cs → c ∈ keep b d cs
  keep-there d cs true m = there m
  keep-there d cs false m = m

  forall-keeps : ∀ i c φ → c ∈ φ → mentions i c ≡ false → c ∈ face-forall i φ
  forall-keeps i c (c ∷ cs) here e = keep-here c (face-forall i cs) (mentions i c) e
  forall-keeps i c (d ∷ cs) (there m) e =
    keep-there d (face-forall i cs) (not (mentions i d)) (forall-keeps i c cs m e)

  -- Completeness: a conjunction that holds with i strictly inside does
  -- not mention i.

  inside-other : ∀ p i l → sat (set p i inside) (l ∷ []) ≡ true → (var l == i) ≡ false
  inside-other p i (lo j) e with j == i | e
  ... | false | _ = refl
  ... | true | ()
  inside-other p i (hi j) e with j == i | e
  ... | false | _ = refl
  ... | true | ()

  and-left : ∀ a b → and a b ≡ true → a ≡ true
  and-left true b _ = refl
  and-left false b ()

  and-right : ∀ a b → and a b ≡ true → b ≡ true
  and-right true b e = e
  and-right false b ()

  inside-free : ∀ p i c → sat (set p i inside) c ≡ true → mentions i c ≡ false
  inside-free p i [] _ = refl
  inside-free p i (l ∷ ls) e =
    let e′ = trans (sym (sat-cons (set p i inside) l ls)) e in
    or-false
      (inside-other p i l (and-left (sat (set p i inside) (l ∷ [])) (sat (set p i inside) ls) e′))
      (inside-free p i ls (and-right (sat (set p i inside) (l ∷ [])) (sat (set p i inside) ls) e′))

  keep-holds : ∀ p c cs (m : Bool) → m ≡ false → sat p c ≡ true → holds p (keep (not m) c cs) ≡ true
  keep-holds p c cs false _ s = or-left (holds p cs) s
  keep-holds p c cs true () s

  keep-rest : ∀ p c cs (b : Bool) → holds p cs ≡ true → holds p (keep b c cs) ≡ true
  keep-rest p c cs true h = or-right (sat p c) h
  keep-rest p c cs false h = h

  forall-complete : ∀ p i φ → holds (set p i inside) φ ≡ true → holds p (face-forall i φ) ≡ true
  forall-complete p i [] ()
  forall-complete p i (c ∷ cs) h =
    or-cases (sat (set p i inside) c) (holds (set p i inside) cs) h
      (λ s →
        let free = inside-free p i c s in
        keep-holds p c (face-forall i cs) (mentions i c) free
          (trans (sym (sat-free p i inside c free)) s))
      (λ r → keep-rest p c (face-forall i cs) (not (mentions i c)) (forall-complete p i cs r))

  -- `(i = 0) ∨ (i = 1)` holds at both endpoints of i, but not inside, and
  -- `∀ i` of it is empty.
  ends : Faces
  ends = (lo 0 ∷ []) ∷ (hi 0 ∷ []) ∷ []

  ends-forall : face-forall 0 ends ≡ []
  ends-forall = refl

  ends-at-ends : ∀ p → (holds (set p 0 at0) ends ≡ true) × (holds (set p 0 at1) ends ≡ true)
  ends-at-ends p = refl , refl

  ends-not-inside : ∀ p → holds (set p 0 inside) ends ≡ false
  ends-not-inside p = refl

  ends-not-forall : ∀ p → holds p (face-forall 0 ends) ≡ false
  ends-not-forall p = refl

----------------------------------------------------------------------
-- hcomp at Glue: Agda 2.8.0's doGlueKanOp (Primitive/Cubical/Glue.hs)
-- computes
--
--   unglue (hcomp {Glue A T e} {ψ} u u0) =
--     hcomp {A} {ψ ∨ φ}
--       (λ i → [ ψ ↦ λ o → unglue (u i o)
--              ; φ ↦ λ o → equivFun (e o) (hfill (T o) ψ u u0 i) ])
--       (unglue u0)
--
-- where hfill ψ u u0 i = hcomp {ψ ∨ ~ i} (λ j → [ψ ↦ u (i ∧ j); ~ i ↦ u0]) u0.
-- That hcomp in A is well formed only if its system agrees with its base
-- `unglue u0` at i0, and its two branches agree where both faces hold.
-- Over the vertex model (an interval value is an endpoint, a face is a
-- Boolean, and `T φ` is its evidence), for any hcomp in T that reduces
-- to its system at i1 where its face holds, proves:
--
-- * `hfill-i0`, `hfill-face`: hfill is u0 at i0, and is u where ψ holds.
-- * `psi-base`, `phi-base`: at i0, the ψ branch and the φ branch are each
--   `unglue u0`, given the input condition `u i0 = u0` on ψ.
-- * `system-base`: the system at i0 is `unglue u0` on ψ ∨ φ.
-- * `system-coherent`: the two branches agree on ψ ∧ φ at every i.
-- * `vertex`: an hcomp with the face rule exists, so the hypotheses can
--   be met.
--
-- A specification proof about the rule, not about eval.ml.
module GlueComposition where
  open FaceSystems using (T; pick; pick-left; pick-cases; or; and)
  open FaceClauses using (trans)
  open import Agda.Builtin.Unit using (⊤; tt)

  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  ~_ : Bool → Bool
  ~ true = false
  ~ false = true

  -- A homogeneous composition in X that, where its face holds, is its
  -- system at i1.
  record Kan (X : Set) : Set where
    field
      hcomp : (φ : Bool) → (Bool → T φ → X) → X → X
      face : ∀ φ u u0 (o : T φ) → hcomp φ u u0 ≡ u true o

  open Kan using (hcomp; face)

  hfill : {X : Set} → Kan X → (ψ : Bool) → (Bool → T ψ → X) → X → Bool → X
  hfill K ψ u u0 i =
    hcomp K (or ψ (~ i)) (λ j → pick ψ (~ i) (u (and i j)) (λ _ → u0)) u0

  hfill-i0 : ∀ {X : Set} (K : Kan X) ψ (u : Bool → T ψ → X) u0 →
    (∀ o → u false o ≡ u0) → hfill K ψ u u0 false ≡ u0
  hfill-i0 K true u u0 start =
    trans (face K true (λ j → pick true true (u (and false j)) (λ _ → u0)) u0 tt) (start tt)
  hfill-i0 K false u u0 _ =
    face K true (λ j → pick false true (u (and false j)) (λ _ → u0)) u0 tt

  hfill-face : ∀ {X : Set} (K : Kan X) (u : Bool → T true → X) u0 i →
    hfill K true u u0 i ≡ u i tt
  hfill-face K u u0 true = face K true (λ j → pick true false (u (and true j)) (λ _ → u0)) u0 tt
  hfill-face K u u0 false = face K true (λ j → pick true true (u (and false j)) (λ _ → u0)) u0 tt

  -- An element of `Glue A [φ ↦ (F , e)]` at a vertex: where φ holds, an
  -- element of F over its image in A.
  record Glued (A F : Set) (φ : Bool) (e : F → A) : Set where
    field
      fiber : T φ → F
      base : A
      coherent : ∀ o → e (fiber o) ≡ base

  open Glued using (fiber; base; coherent)

  module _ {A F : Set} (φ : Bool) (e : F → A) (KF : Kan F)
    (ψ : Bool) (u : Bool → T ψ → Glued A F φ e) (u0 : Glued A F φ e) where

    psi-branch : Bool → T ψ → A
    psi-branch i o = base (u i o)

    phi-branch : Bool → T φ → A
    phi-branch i o = e (hfill KF ψ (λ j o′ → fiber (u j o′) o) (fiber u0 o) i)

    system : Bool → T (or ψ φ) → A
    system i = pick ψ φ (psi-branch i) (phi-branch i)

    module _ (start : ∀ o → u false o ≡ u0) where
      psi-base : ∀ o → psi-branch false o ≡ base u0
      psi-base o = cong base (start o)

      phi-base : ∀ o → phi-branch false o ≡ base u0
      phi-base o =
        trans
          (cong e (hfill-i0 KF ψ (λ j o′ → fiber (u j o′) o) (fiber u0 o)
            (λ o′ → cong (λ g → fiber g o) (start o′))))
          (coherent u0 o)

      system-base : ∀ y → system false y ≡ base u0
      system-base y = pick-cases ψ φ (psi-branch false) (phi-branch false) y psi-base phi-base

    system-coherent : ∀ i (o : T ψ) (o′ : T φ) → psi-branch i o ≡ phi-branch i o′
    system-coherent i o o′ = go ψ u o
      where
        sym′ : {X : Set} {x y : X} → x ≡ y → y ≡ x
        sym′ refl = refl

        go : (ψ′ : Bool) (v : Bool → T ψ′ → Glued A F φ e) (o : T ψ′) →
          base (v i o) ≡ e (hfill KF ψ′ (λ j o″ → fiber (v j o″) o′) (fiber u0 o′) i)
        go true v tt =
          trans (sym′ (coherent (v i tt) o′))
            (cong e (sym′ (hfill-face KF (λ j o″ → fiber (v j o″) o′) (fiber u0 o′) i)))
        go false v ()

  -- The hypotheses can be met: at a vertex, an hcomp whose face does not
  -- hold may return its base.
  vertex : (X : Set) → Kan X
  vertex X = record { hcomp = h ; face = rule }
    where
      h : (φ : Bool) → (Bool → T φ → X) → X → X
      h true u _ = u true tt
      h false _ u0 = u0

      rule : ∀ φ u u0 (o : T φ) → h φ u u0 ≡ u true o
      rule true u u0 tt = refl
      rule false u u0 ()
