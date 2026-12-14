{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- expect: reject
-- error: closing tag </span> does not match <p>
-- at: 33:42
-- A counter whose markup elaborates to `element`, `attr`, `constant`,
-- `on`, `text` and `show` of `ui.core`, with the lists of its `[]` and
-- `_∷_`.
module mismatched_tag where

open import prelude.list using (List; []; _∷_)
open import prelude.nat using (ℕ; suc; _*_)
open import prelude.string using (String; from-list; show-ℕ)
open import ui.html using (div; p; button; input; class; placeholder; click; input-event)

record Backend : Set where

open import ui.core Backend using
  ( _>>=_; return; signal; observe; constant; computed; _<$>_; set; modify
  ; react; attr; text; show; element; void; []; _∷_; ClientView
  )

decimal : ℕ → String
decimal n = from-list (show-ℕ n)

counter : ClientView
counter = do
  count ← signal 0
  let doubled = computed count (λ n → n * 2)
  return html⟦
    <div class="counter">
      <p>Count: {decimal <$> observe count}</p>
      <p>Doubled: {decimal <$> doubled}</span>
      <button onClick={modify count suc}>Increment</button>
      <button onClick={set count 0}>
        Reset
      </button>
      <input placeholder="Step" onInput={λ _ → modify count suc}/>
    </div>
  ⟧
