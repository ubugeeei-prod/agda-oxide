{-# OPTIONS --safe --without-K #-}

-- A routes folder resolved by both checkers.
module router.examples where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (tt; _,_; fst; snd)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String)
open import router.route using (Path; match; static; param; rest)
open import router.tree using
  (Tree; page; folder; pages; route; file; well-formed?; resolve; Match)

-- routes/
--   index, about
--   users/index, users/new, users/[id]
--   docs/[...slug]
routes : List Tree
routes =
  page "index" ∷
  page "about" ∷
  folder "users" (page "index" ∷ page "new" ∷ page "[id]" ∷ []) ∷
  folder "docs" (page "[...slug]" ∷ []) ∷ []

checked : well-formed? routes ≡ true
checked = refl

file-of : Maybe Match → Maybe (List String)
file-of (just m) = just (file (fst m))
file-of nothing = nothing

home : file-of (resolve routes []) ≡ just ("index" ∷ [])
home = refl

-- A fixed segment wins over a parameter.
new-user : file-of (resolve routes ("users" ∷ "new" ∷ [])) ≡
  just ("users" ∷ "new" ∷ [])
new-user = refl

user : file-of (resolve routes ("users" ∷ "7" ∷ [])) ≡
  just ("users" ∷ "[id]" ∷ [])
user = refl

-- The parameters have the type the route declares.
user-id : match (static "users" ∷ param "id" ∷ []) ("users" ∷ "7" ∷ []) ≡
  just ("7" , tt)
user-id = refl

docs : match (static "docs" ∷ rest "slug" ∷ []) ("docs" ∷ "a" ∷ "b" ∷ []) ≡
  just (("a" ∷ "b" ∷ []) , tt)
docs = refl

missing : file-of (resolve routes ("users" ∷ "7" ∷ "edit" ∷ [])) ≡ nothing
missing = refl

-- `[id]` beside `[slug]`, and `about` beside `about/index`, are conflicts.
two-parameters : well-formed? (folder "users" (page "[id]" ∷ page "[slug]" ∷ []) ∷ []) ≡ false
two-parameters = refl

page-and-index : well-formed? (page "about" ∷ folder "about" (page "index" ∷ []) ∷ []) ≡ false
page-and-index = refl
