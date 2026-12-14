{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- expect: accept
-- A keyed list: `<For>` renders each todo with the function in its braces,
-- and a todo keeps its node across changes because its key is its text.
module todos where

open import prelude.list using (List; []; _∷_)
open import prelude.string using (String; _≟ˢ_)
open import ui.html using (ul; li)

record Backend : Set where

open import ui.core Backend using
  ( _>>=_; return; signal; observe; constant; text; show; element; for; []; _∷_
  ; ClientView
  )

todos : ClientView
todos = do
  items ← signal ("milk" ∷ "eggs" ∷ [])
  return html⟦
    <ul>
      <For each={observe items} key={λ item → item} by={_≟ˢ_}>
        {λ item → html⟦<li>{constant item}</li>⟧}
      </For>
    </ul>
  ⟧
