{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- A keyed list with buttons that add, remove and reorder items. Each item's
-- key is its text, so an item that stays keeps its node.
module keyed_todos where

open import prelude.list using (List; []; _∷_; _++_; reverse; drop)
open import prelude.nat using (ℕ; suc)
open import prelude.string using (String; _≟ˢ_; _++ˢ_; from-list; show-ℕ)
open import prelude.logic using (⊤)
open import ui.html using (div; ul; li; button; class; click)

record Backend : Set where

open import ui.core Backend using
  ( _>>=_; _>>_; return; signal; observe; constant; sample; modify; react
  ; attr; text; show; element; for; []; _∷_; Action; ClientView
  )

-- Append a numbered item.
add : ∀ {R} → R (List String) → R ℕ → Action R ⊤
add items next = do
  n ← sample (observe next)
  modify next suc
  modify items (λ xs → xs ++ (("item " ++ˢ from-list (show-ℕ n)) ∷ []))

todos : ClientView
todos = do
  items ← signal ("milk" ∷ "eggs" ∷ "bread" ∷ [])
  next ← signal 0
  return html⟦
    <div class="todos">
      <ul>
        <For each={observe items} key={λ item → item} by={_≟ˢ_}>
          {λ item → html⟦<li>{constant item}</li>⟧}
        </For>
      </ul>
      <button onClick={add items next}>Add</button>
      <button onClick={modify items (drop 1)}>Remove first</button>
      <button onClick={modify items reverse}>Reverse</button>
    </div>
  ⟧
