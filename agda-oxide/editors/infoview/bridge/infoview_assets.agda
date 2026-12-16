{-# OPTIONS --safe --without-K #-}

module infoview_assets where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Dune generates the module from the checked-in build of the page: one
-- string per file a browser loads. The page loads the script and the
-- stylesheet it names, so each served name has exactly one asset.

data Asset : Set where
  index-html infoview-js infoview-css : Asset

data Kind : Set where
  html javascript css : Kind

kind : Asset → Kind
kind index-html = html
kind infoview-js = javascript
kind infoview-css = css

-- Each kind of content comes from one asset.
asset-of : Kind → Asset
asset-of html = index-html
asset-of javascript = infoview-js
asset-of css = infoview-css

asset-of-kind : ∀ a → asset-of (kind a) ≡ a
asset-of-kind index-html = refl
asset-of-kind infoview-js = refl
asset-of-kind infoview-css = refl
