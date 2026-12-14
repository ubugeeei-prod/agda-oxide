{-# OPTIONS --safe --without-K #-}

-- The signal-based counter of `ui.examples`, driven from JavaScript. The
-- page mounts `start`'s DOM once; each click calls `click`, which commits
-- one batch to the signal runtime and returns the DOM patch of that batch's
-- sweep. The host applies the patch to the live nodes: no virtual DOM and no
-- re-render. `click-shown` is lane B's theorem that the patched DOM is the
-- view rendered afresh.
module signal_counter where

open import prelude.equality using (_≡_; refl)
open import prelude.logic using (⊤; tt; _×_; _,_; fst; snd)
open import signals.graph using (batch; unchanged; propagate; changed; values)
open import signals.runtime using (cache)
open import ui.dom using (Node; Patch; patch)
open import ui.examples using (counter; counter-view; increment; counter-dom)
open import ui.mount using (Screen; mount; dispatch; state; dom; Shown; mount-shown; dispatch-shown)
open import ui.view using (plan)

start : Screen counter ⊤
start = mount counter-view (0 , tt)

-- The next screen, and the patch that turns the old DOM into its DOM.
click : Screen counter ⊤ → Screen counter ⊤ × Patch
click sc = fst (dispatch counter-view writes sc) , plan counter-view (changed r) (values r)
  where
  writes = increment (cache (state sc))
  r = propagate counter (batch writes (unchanged counter)) (cache (state sc))

current : Screen counter ⊤ → Node
current = dom

click-shown : ∀ sc → Shown counter-view sc → Shown counter-view (fst (click sc))
click-shown sc = dispatch-shown counter-view (increment (cache (state sc))) sc

-- Two clicks from zero show two, by evaluation in both checkers.
twice : dom (fst (click (fst (click start)))) ≡ counter-dom 2
twice = refl

-- The patch of a click turns the shown DOM into the next one.
patched : patch (snd (click start)) (dom start) ≡ dom (fst (click start))
patched = refl
