{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- The counter of the UI design notes, written in markup. The page's runtime
-- sets the component up, mounts its view once, binds each signal to the
-- node it shows, and runs each handler's action when its event fires: the
-- host attaches no handler of its own. The names of tags, attributes and
-- events come from `ui.html`, through the functions exported below.
module html_counter where

open import prelude.list using (List; []; _∷_)
open import prelude.nat using (ℕ; suc; _*_)
open import prelude.string using (String; from-list; show-ℕ)
open import ui.html using (Tag; Attr; Event; tag-name; attr-name; event-name; div; p; button; class; click)

record Backend : Set where

open import ui.core Backend using
  ( _>>=_; return; signal; observe; constant; computed; _<$>_; set; modify; ClientView
  ; react; attr; text; show; element; []; _∷_
  ; Prog; Op; Signal; View; Handler; Props; Children; Phase; setup; action
  )
open import ui.availability using (ready; never; client)
open import ui.html using (flow)

decimal : ℕ → String
decimal n = from-list (show-ℕ n)

counter : ClientView
counter = do
  count ← signal 0
  let doubled = computed count (λ n → n * 2)
  return html⟦
    <div class="counter">
      <p>Count: {decimal <$> observe count}</p>
      <p>Doubled: {decimal <$> doubled}</p>
      <button onClick={modify count suc}>Increment</button>
      <button onClick={set count 0}>Reset</button>
    </div>
  ⟧

-- Names for the runtime.

tag : Tag → String
tag = tag-name

attribute : ∀ {t A} → Attr t A → String
attribute = attr-name

event : ∀ {t P} → Event t P → String
event = event-name

-- The shapes the runtime reads, named so that the generated declarations
-- describe them: the runtime is type-checked against those declarations.
shapes : (R : Set → Set) → Prog R (setup client) (View R ready never flow) →
  Prog R action ℕ → Signal R ready never String → Handler R div →
  Props R ready never div → Children R ready never flow → ℕ
shapes _ _ _ _ _ _ _ = 0
