{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- expect: reject
-- error: <For> takes each={…}, key={…} and by={…}, once each
-- at: 22:6
-- A keyed list needs its key and the decision of its equality.
module for_without_key where

open import prelude.list using (List; []; _∷_)
open import ui.html using (div; p)

record Backend : Set where

open import ui.core Backend using
  ( _>>=_; return; signal; observe; constant; show; element; for; []; _∷_
  ; ClientView
  )

todos : ClientView
todos = return html⟦
  <div>
    <For each={constant ("milk" ∷ [])}>
      {λ item → html⟦<p>{constant item}</p>⟧}
    </For>
  </div>
⟧
