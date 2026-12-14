{-# OPTIONS --safe --without-K #-}

-- Asynchronous values after Solid's resources and React's Suspense.
--
-- A resource is a source signal whose value is pending, ready or failed;
-- the host writes it when a promise settles. A boundary adds a computed node
-- that tells whether the resource is pending, and switches between a
-- fallback and its content on that node. Because a boundary is an ordinary
-- switch, the no-VDOM theorem covers every change between fallback and
-- content, and `boundary-consistent` shows that a mounted boundary shows the
-- fallback exactly while its resource is pending.
module ui.resource where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.equality using (_≡_; refl; cong; trans; sym)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (tt; _,_)
open import signals.graph using
  ( Ctx; Graph; Env; _∋_; here; there; lookup; []; _∷_; signal; computed
  ; Source; this; past-computed; Write; _←_; eval
  )
open import signals.runtime using (cache; sources; WellFormed)
open import ui.dom using (Node)
open import ui.html using (Kind)
open import ui.view using (live; View; switch; render; choose)
open import ui.mount using (Screen; Shown; state; dom)

data Resource (E A : Set) : Set where
  pending : Resource E A
  ready : A → Resource E A
  failed : E → Resource E A

is-pending : ∀ {E A} → Resource E A → Bool
is-pending pending = true
is-pending (ready _) = false
is-pending (failed _) = false

resource-eq : ∀ {E A} → DecEq E → DecEq A → DecEq (Resource E A)
resource-eq _ _ pending pending = yes refl
resource-eq _ _ pending (ready _) = no (λ ())
resource-eq _ _ pending (failed _) = no (λ ())
resource-eq _ _ (ready _) pending = no (λ ())
resource-eq _ eq-a (ready x) (ready y) = ready-dec (eq-a x y)
  where
  ready-dec : ∀ {E A} {x y : A} → Dec (x ≡ y) → Dec (ready {E} x ≡ ready y)
  ready-dec (yes refl) = yes refl
  ready-dec (no ne) = no (λ { refl → ne refl })
resource-eq _ _ (ready _) (failed _) = no (λ ())
resource-eq _ _ (failed _) pending = no (λ ())
resource-eq _ _ (failed _) (ready _) = no (λ ())
resource-eq eq-e _ (failed x) (failed y) = failed-dec (eq-e x y)
  where
  failed-dec : ∀ {E A} {x y : E} → Dec (x ≡ y) → Dec (failed {A = A} x ≡ failed y)
  failed-dec (yes refl) = yes refl
  failed-dec (no ne) = no (λ { refl → ne refl })

bool-eq : DecEq Bool
bool-eq true true = yes refl
bool-eq true false = no (λ ())
bool-eq false true = no (λ ())
bool-eq false false = yes refl

-- Extend a graph with a resource and the node that tells whether it is
-- pending.
with-resource : ∀ {Γ} (E A : Set) → Graph Γ → DecEq E → DecEq A →
  Graph (Bool ∷ Resource E A ∷ Γ)
with-resource E A G eq-e eq-a =
  computed (signal G (resource-eq eq-e eq-a)) bool-eq (here ∷ [])
    (λ { (r , tt) → is-pending r })

module _ {Γ : Ctx} {E A : Set} {G : Graph Γ} {eq-e : DecEq E} {eq-a : DecEq A} where

  private
    R : Graph (Bool ∷ Resource E A ∷ Γ)
    R = with-resource E A G eq-e eq-a

  -- The handle the host writes when the promise settles.
  resource : Source R (Resource E A)
  resource = past-computed this

  settle-ready : A → Write R
  settle-ready a = resource ← ready a

  settle-failed : E → Write R
  settle-failed e = resource ← failed e

  refetch : Write R
  refetch = resource ← pending

  -- A Suspense boundary: the fallback while the resource is pending, the
  -- content otherwise.
  boundary : ∀ {k} → View R live k → View R live k → View R live k
  boundary fallback content = switch here fallback content

  shows : ∀ {k} → View R live k → View R live k → Env (Bool ∷ Resource E A ∷ Γ) →
    Node
  shows fallback content vs =
    choose (is-pending (lookup vs (there here))) fallback content vs

  -- The computed node holds whether the resource is pending.
  pending-node : ∀ s → lookup (eval R s) here ≡
    is-pending (lookup (eval R s) (there here))
  pending-node (_ , _) = refl

  -- Every mounted boundary shows its fallback exactly while the resource
  -- is pending, whatever sequence of batches led to its state.
  boundary-consistent : ∀ {k C} (fallback content : View R live k)
    (sc : Screen R C) → Shown (boundary fallback content) sc →
    dom sc ≡ shows fallback content (cache (state sc))
  boundary-consistent fallback content sc s =
    trans (Shown.current s)
      (at (cache (state sc)) (WellFormed.consistent (Shown.well s)))
    where
    at : ∀ vs → vs ≡ eval R (sources (state sc)) →
      choose (lookup vs here) fallback content vs ≡ shows fallback content vs
    at _ refl = cong (λ b → choose b fallback content (eval R (sources (state sc))))
      (pending-node (sources (state sc)))
