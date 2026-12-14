{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- expect: reject
-- error: this fragment needs exactly one child here
-- at: 18:20
-- A view is one node, so a fragment that is the whole view must hold one.
module fragment_root where

open import prelude.list using (List; []; _∷_)
open import ui.html using (p)

record Backend : Set where

open import ui.core Backend using
  ( return; text; element; []; _∷_; ClientView )

rows : ClientView
rows = return html⟦<><p>One</p><p>Two</p></>⟧
