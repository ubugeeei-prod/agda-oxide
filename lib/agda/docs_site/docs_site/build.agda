{-# OPTIONS --safe --without-K #-}

-- The sources of the Ag2O documentation pages, built from Markdown. Each
-- page is what `apps/docs` expects of a page source: a title, a
-- description and one `<article>`. The site's `layoutDocsPage` adds the
-- frame. The build task `./x docs` compiles `build-encoded` to JavaScript,
-- hands it the encoded Markdown files and writes the files it returns.
module docs_site.build where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.logic using (_×_; _,_)
open import markdown.file_map using (encode; decode)
open import markdown.options using (allowlisted)
open import markdown.html using
  (Node; element; void; newline; _≔_; text-of; head; body; title; meta; article;
   lang; charset; name; content)
  renaming (html to html-tag; text to text-node)
open import markdown.site using
  (Config; config; Theme; theme; Frame; frame; Site; build)

private
  s : String → List Char
  s = primStringToList

  layout : Frame → List Node
  layout (frame site page-title description style home navigation outline body′) =
    element html-tag ((lang ≔ text-of (s "en")) ∷ [])
      (newline ∷
       element head []
         (newline ∷
          void meta ((charset ≔ text-of (s "utf-8")) ∷ []) ∷ newline ∷
          void meta ((name ≔ text-of (s "viewport")) ∷
                     (content ≔ text-of (s "width=device-width, initial-scale=1")) ∷ []) ∷ newline ∷
          element title [] (text-node (text-of (page-title ++ s " — " ++ site)) ∷ []) ∷ newline ∷
          void meta ((name ≔ text-of (s "description")) ∷ (content ≔ text-of description) ∷ []) ∷
          newline ∷ []) ∷ newline ∷
       element body [] (newline ∷ element article [] (newline ∷ body′) ∷ newline ∷ []) ∷
       newline ∷ []) ∷
    newline ∷ []

docs-theme : Theme
docs-theme = theme (s "agda.css") (s "/* Built by ag2o-markdown. */\n") layout

-- Raw HTML in the pages is rebuilt from the allowlist.
docs-config : Config
docs-config = config (s "Ag2O") docs-theme allowlisted

-- The built files for the encoded source files, or nothing when the input
-- is not an encoded file map.
build-encoded : String → String
build-encoded input = primStringFromList (from (decode (primStringToList input)))
  where
  from : Maybe (List (List Char × List Char)) → List Char
  from (just sources) = encode (Site.files (build docs-config sources))
  from nothing = []
