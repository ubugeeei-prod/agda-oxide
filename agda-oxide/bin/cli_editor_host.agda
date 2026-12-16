{-# OPTIONS --safe --without-K #-}

module cli_editor_host where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The server path that editors run. Paths are opaque; [same] says
-- whether the search-path link resolves to the running executable.
data Path : Set where
  explicit running link : Path

server : Maybe Path → Maybe Path → Bool → Path
server (just p) _ _ = p
server nothing (just l) true = l
server nothing (just _) false = running
server nothing nothing _ = running

explicit-wins : ∀ p l same → server (just p) l same ≡ p
explicit-wins p l same = refl

-- A link is chosen only when it resolves to the running executable.
link-resolves : ∀ same → server nothing (just link) same ≡ link →
  same ≡ true
link-resolves true refl = refl
link-resolves false ()

-- Without a link, the running executable is used.
no-link-running : ∀ same → server nothing nothing same ≡ running
no-link-running same = refl
