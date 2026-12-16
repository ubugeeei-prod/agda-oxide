{-# OPTIONS --safe --without-K #-}

module host_paths where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Editors round-trip through their command-line names.
data Editor : Set where
  vscode neovim emacs helix zed : Editor

data Name : Set where
  vscode-name neovim-name emacs-name helix-name zed-name code nvim hx other : Name

editor-name : Editor → Name
editor-name vscode = vscode-name
editor-name neovim = neovim-name
editor-name emacs = emacs-name
editor-name helix = helix-name
editor-name zed = zed-name

editor-of-name : Name → Maybe Editor
editor-of-name vscode-name = just vscode
editor-of-name code = just vscode
editor-of-name neovim-name = just neovim
editor-of-name nvim = just neovim
editor-of-name emacs-name = just emacs
editor-of-name helix-name = just helix
editor-of-name hx = just helix
editor-of-name zed-name = just zed
editor-of-name other = nothing

name-round-trip : ∀ e → editor-of-name (editor-name e) ≡ just e
name-round-trip vscode = refl
name-round-trip neovim = refl
name-round-trip emacs = refl
name-round-trip helix = refl
name-round-trip zed = refl

-- A variable as the environment gives it: absent, relative or absolute.
-- Resolution reads a variable only without a prefix, and only an absolute
-- value, as the XDG specification requires.
data Value : Set where
  unset relative absolute : Value

read : Maybe Bool → Value → Bool
read (just _) _ = false
read nothing absolute = true
read nothing unset = false
read nothing relative = false

prefix-ignores : ∀ p v → read (just p) v ≡ false
prefix-ignores p v = refl

relative-ignored : ∀ prefix → read prefix relative ≡ false
relative-ignored (just _) = refl
relative-ignored nothing = refl
