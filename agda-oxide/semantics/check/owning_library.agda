{-# OPTIONS --safe --without-K #-}

module owning_library where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A model of the import search that a module's owning library extends.
-- After the module's own root come the include directories of its
-- library and of the libraries it depends on, then the explicit
-- [--include] directories. [ag2o check] and the language server both
-- search in this order. owning_library_test.ml and the command and
-- language server tests check the implementation; this model does not
-- prove it.

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The first directory where [found] finds the module.
search : {D F : Set} → (D → Maybe F) → List D → Maybe F
search found [] = nothing
search found (d ∷ ds) with found d
... | just f = just f
... | nothing = search found ds

roots : {D : Set} → List D → List D → List D
roots library explicit = library ++ explicit

-- A module that a library include directory provides is never shadowed
-- by an explicit include directory.
library-first : {D F : Set} (found : D → Maybe F) (library explicit : List D)
  {f : F} → search found library ≡ just f →
  search found (roots library explicit) ≡ just f
library-first found [] explicit ()
library-first found (d ∷ ds) explicit p with found d
... | just g = p
... | nothing = library-first found ds explicit p

-- Without a library, or with --no-libraries, only the explicit include
-- directories are searched.
no-library : {D : Set} (explicit : List D) → roots [] explicit ≡ explicit
no-library explicit = refl

just≢nothing : {F A : Set} {g : F} → just g ≡ nothing → A
just≢nothing ()

-- What a library does not provide is searched for in the explicit
-- include directories, in their order.
explicit-after : {D F : Set} (found : D → Maybe F) (library explicit : List D) →
  search found library ≡ nothing →
  search found (roots library explicit) ≡ search found explicit
explicit-after found [] explicit p = refl
explicit-after found (d ∷ ds) explicit p with found d
... | just g = just≢nothing p
... | nothing = explicit-after found ds explicit p
