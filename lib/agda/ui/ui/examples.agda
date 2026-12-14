{-# OPTIONS --safe --without-K #-}

-- Views written in agdax and run through render and plan. Each check
-- reduces by evaluation, so both checkers execute the code to accept it.
module ui.examples where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; tt; _,_; fst)
open import prelude.maybe using (nothing; just)
open import prelude.nat using (ℕ; zero; suc; _≟ℕ_)
open import prelude.string using (String; from-list; show-ℕ; _≟ˢ_)
open import signals.graph using
  ( Ctx; Env; Graph; ∅; signal; Source; this; here; there; lookup; Write; _←_
  ; propagate; eval; values; changed; batch; unchanged
  )
open import ui.dom using (Node; element; patch)
open import ui.html using (div; p; button; input; class; value; click; input-event)
open import ui.view using (live; View; text; show; render; plan)
open import ui.mount using (Screen; mount; dispatch; dom)
open import ui.resource using
  (Resource; pending; ready; failed; with-resource; boundary; settle-ready)
open import ui.agdax using (_≔_; _⇐_; on_⇒_; _&_; _∙_; ⟨_∣_⟩_⟨/_⟩; ⟨_⟩_⟨/_⟩; ⟨_∣_/⟩)

------------------------------------------------------------------------
-- A counter

counter : Graph (ℕ ∷ [])
counter = signal ∅ _≟ℕ_

count : Source counter ℕ
count = this

decimal : ℕ → String
decimal n = from-list (show-ℕ n)

increment : Env (ℕ ∷ []) → List (Write counter)
increment vs = count ← suc (lookup vs here) ∷ []

counter-view : View counter live _
counter-view =
  ⟨ div ∣ class ≔ "counter" ⟩
    ⟨ p ⟩ text "Count: " ∙ show here decimal ⟨/ p ⟩ ∙
    ⟨ button ∣ class ≔ "increment" & on click ⇒ (λ _ → increment) ⟩
      text "+"
    ⟨/ button ⟩
  ⟨/ div ⟩

counter-dom : ℕ → Node
counter-dom n =
  element "div" (("class" , just "counter") ∷ [])
    ( element "p" [] (ui.dom.text "Count: " ∷ ui.dom.text (decimal n) ∷ [])
    ∷ element "button" (("class" , just "increment") ∷ [])
        (ui.dom.text "+" ∷ [])
    ∷ [])

rendered : render counter-view (3 , tt) ≡ counter-dom 3
rendered = refl

-- A click commits one batch and patches only the bound text node.
screen : Screen counter ⊤
screen = mount counter-view (3 , tt)

clicked : dom (fst (dispatch counter-view (increment (3 , tt)) screen)) ≡
  counter-dom 4
clicked = refl

------------------------------------------------------------------------
-- Suspense, after the message example of mreact and React 19

message-graph : Graph (Bool ∷ Resource String String ∷ [])
message-graph = with-resource String String ∅ _≟ˢ_ _≟ˢ_

content-of : Resource String String → String
content-of pending = ""
content-of (ready m) = m
content-of (failed e) = e

message-view : View message-graph live _
message-view =
  boundary
    (⟨ p ⟩ text "Downloading message..." ⟨/ p ⟩)
    (⟨ p ⟩ text "Here is the message: " ∙ show (there here) content-of ⟨/ p ⟩)

waiting : Screen message-graph ⊤
waiting = mount message-view (pending , tt)

waiting-dom : dom waiting ≡
  element "p" [] (ui.dom.text "Downloading message..." ∷ [])
waiting-dom = refl

arrived : dom (fst (dispatch message-view (settle-ready "hello" ∷ []) waiting)) ≡
  element "p" [] (ui.dom.text "Here is the message: " ∷ ui.dom.text "hello" ∷ [])
arrived = refl
