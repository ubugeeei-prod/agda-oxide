{-# OPTIONS --safe --without-K #-}

-- Executable cases for the site generator: a two-page site with a copied
-- file, a rewritten link, a broken link and the navigation.
module markdown.site_cases where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.list using (List; []; _∷_; map)
open import prelude.logic using (_×_; _,_)
open import markdown.options using (escaped)
open import markdown.site using
  (File-map; Site; build; config; default-theme; Page; output; page-blocks;
   blocks-links; navigation-targets; broken; Broken; relative)

private
  s : String → List Char
  s = primStringToList

  inputs : File-map
  inputs =
    (s "guide/intro.md" , s "# Intro\nBack to [home](../index.md).\n") ∷
    (s "index.md" , s "---\ntitle: Home\norder: 1\n---\n# Welcome\nSee [the guide](guide/intro.md#start), [missing](nope.md) and [ox](https://ox-content.dev).\n") ∷
    (s "logo.svg" , s "<svg/>") ∷ []

  built : Site
  built = build (config (s "Docs") default-theme escaped) inputs

  first : ∀ {A B : Set} → A × B → A
  first (a , _) = a

generated-files :
  map first (Site.files built) ≡
  s "index.html" ∷ s "guide/intro.html" ∷ s "logo.svg" ∷ s "style.css" ∷ s "search.json" ∷ []
generated-files = refl

page-order : map Page.title (Site.pages built) ≡ s "Home" ∷ s "Intro" ∷ []
page-order = refl

rewritten-links :
  map (λ p → blocks-links (page-blocks (Site.outputs built) p)) (Site.pages built) ≡
  (s "guide/intro.html#start" ∷ s "https://ox-content.dev" ∷ []) ∷ (s "../" ∷ []) ∷ []
rewritten-links = refl

broken-links : Site.diagnostics built ≡ broken (s "index.md") (s "nope.md") ∷ []
broken-links = refl

navigation-from-guide :
  navigation-targets (Site.pages built) (s "guide/intro.html") ≡
  s "../" ∷ s "intro.html" ∷ []
navigation-from-guide = refl

private
  second : ∀ {A B : Set} → A × B → B
  second (_ , b) = b

  guide-page : List (List Char × List Char) → List Char
  guide-page (_ ∷ (_ , html) ∷ _) = html
  guide-page _ = []

guide-html :
  guide-page (Site.files built) ≡ s
    "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n<title>Intro · Docs</title>\n<link rel=\"stylesheet\" href=\"../style.css\" />\n</head>\n<body>\n<header><a href=\"../\">Docs</a></header>\n<nav>\n<ul>\n<li><a href=\"../\">Home</a></li>\n<li><a href=\"intro.html\">Intro</a></li>\n</ul>\n</nav>\n<main>\n<h1 id=\"intro\">Intro</h1>\n<p>Back to <a href=\"../\">home</a>.</p>\n</main>\n</body>\n</html>\n"
guide-html = refl
