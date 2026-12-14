{-# OPTIONS --safe --without-K #-}

-- A mounted view: the signal runtime together with the DOM it shows.
--
-- Every update commits one batch to the runtime and patches the DOM with
-- the plan of that batch's sweep. The theorem `update-shown` composes the
-- glitch freedom of the sweep with the correctness of update plans: after
-- any sequence of updates, the DOM equals the view rendered afresh from the
-- current signal values.
module ui.mount where

open import prelude.equality using (_≡_; refl; trans; cong)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (_×_; _,_; fst; snd)
open import signals.graph using
  ( Ctx; Graph; Env; Sources; eval; Patch; unchanged; propagate; values
  ; changed; Write; batch; sweep; Agrees; unchanged-node
  )
open import signals.runtime using
  ( Runtime; runtime; cache; Output; start; settle; commit; WellFormed
  ; well-formed; start-well-formed; commit-well-formed
  )
open import ui.dom using (Node; patch)
open import ui.html using (Kind)
open import ui.view using (live; View; render; plan; Stable; plan-correct)

record Screen {Γ : Ctx} (G : Graph Γ) (C : Set) : Set₁ where
  constructor screen
  field
    state : Runtime G C
    dom : Node

open Screen public using (state; dom)

module _ {Γ : Ctx} {G : Graph Γ} {C : Set} {k : Kind} (v : View G live k) where

  mount : Sources G → Screen G C
  mount s = screen (start G s) (render v (eval G s))

  -- Commit a batch and patch the DOM from the same sweep.
  update : Patch G → Screen G C → Screen G C × Output C
  update p (screen rt d) = finish (propagate G p (cache rt))
    where
    finish : _ → Screen G C × Output C
    finish r = screen (fst (settle p rt r)) (patch (plan v (changed r) (values r)) d)
      , snd (settle p rt r)

  -- Run the writes a handler returned as one batch.
  dispatch : List (Write G) → Screen G C → Screen G C × Output C
  dispatch ws sc = update (batch ws (unchanged G)) sc

  -- The runtime is well formed and the DOM is the view of its values.
  record Shown (sc : Screen G C) : Set₁ where
    constructor shown
    field
      well : WellFormed (state sc)
      current : dom sc ≡ render v (cache (state sc))

  mount-shown : ∀ s → Shown (mount s)
  mount-shown s = shown (start-well-formed G s) refl

  update-shown : ∀ p sc → Shown sc → Shown (fst (update p sc))
  update-shown p (screen (runtime s _ es ls n) _) (shown (well-formed refl sub iss dis) refl) =
    shown (commit-well-formed p (runtime s (eval G s) es ls n)
        (well-formed refl sub iss dis))
      (plan-correct stable v)
    where
    r = propagate G p (eval G s)
    stable : Stable {G = G} (changed r) (eval G s) (values r)
    stable x clear =
      unchanged-node {m = changed r} x (Agrees.exact (sweep G s p)) clear

  dispatch-shown : ∀ ws sc → Shown sc → Shown (fst (dispatch ws sc))
  dispatch-shown ws sc = update-shown (batch ws (unchanged G)) sc
