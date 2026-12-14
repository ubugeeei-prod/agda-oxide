{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- expect: accept
-- Fragments spread their children into the parent, character references
-- in text are decoded, and a bare attribute is `attr k (constant true)`.
module fragments where

open import prelude.bool using (true)
open import prelude.list using (List; []; _∷_)
open import ui.html using (div; p; button; hidden; disabled)

record Backend : Set where

open import ui.core Backend using
  ( return; constant; attr; text; element; []; _∷_; ClientView )

rows : ClientView
rows = return html⟦
  <div>
    <>
      <p>Fish &amp; chips &lt;3</p>
      <p hidden>Not shown</p>
    </>
    <button disabled>Off</button>
    {<><p>Alone</p></>}
  </div>
⟧
