{-# OPTIONS --safe --without-K #-}

module editor_recipes where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An editor without a built-in language client needs its bundled
-- extension; the others are wired to ag2o lsp from configuration alone.
-- Assets are modelled only by whether any are bundled.
data Editor : Set where
  vscode neovim emacs helix zed : Editor

needs-assets : Editor → Bool
needs-assets vscode = true
needs-assets zed = true
needs-assets neovim = false
needs-assets emacs = false
needs-assets helix = false

data Recipe : Set where
  targets : Recipe
  not-bundled : Recipe

recipe : Editor → Bool → Recipe
recipe e bundled with needs-assets e
... | false = targets
... | true with bundled
...   | true = targets
...   | false = not-bundled

data NeedsAssets : Editor → Set where
  vscode-needs : NeedsAssets vscode
  zed-needs : NeedsAssets zed

-- Only an editor that needs assets can be refused for lacking them.
not-bundled-needs : ∀ e b → recipe e b ≡ not-bundled → NeedsAssets e
not-bundled-needs vscode false refl = vscode-needs
not-bundled-needs vscode true ()
not-bundled-needs zed false refl = zed-needs
not-bundled-needs zed true ()
not-bundled-needs neovim _ ()
not-bundled-needs emacs _ ()
not-bundled-needs helix _ ()

-- Without assets, VS Code and Zed are refused.
vscode-unbundled : recipe vscode false ≡ not-bundled
vscode-unbundled = refl

zed-unbundled : recipe zed false ≡ not-bundled
zed-unbundled = refl
