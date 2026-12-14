{-# OPTIONS --safe --without-K #-}

-- The DOM as the browser holds it: untyped elements, attributes and text,
-- and the structural patches that an update plan applies to it.
module ui.dom where

open import prelude.list using (List; []; _∷_)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String)

-- An attribute is present with a value, or absent.
Attribute : Set
Attribute = String × Maybe String

data Node : Set where
  text : String → Node
  element : String → List Attribute → List Node → Node

-- A patch has the shape of the tree it applies to. `keep` leaves a node
-- alone, so a patch only touches the nodes that a changed signal reaches.
data Patch : Set
data Children : Set

data Patch where
  keep : Patch
  set-text : String → Patch
  replace : Node → Patch
  -- One entry per attribute: `nothing` keeps it, `just v` sets it to `v`.
  update : List (Maybe (Maybe String)) → Children → Patch

data Children where
  each-child : List Patch → Children
  set-children : List Node → Children

patch-attributes : List (Maybe (Maybe String)) → List Attribute →
  List Attribute
patch-attributes [] as = as
patch-attributes (_ ∷ _) [] = []
patch-attributes (nothing ∷ ps) (a ∷ as) = a ∷ patch-attributes ps as
patch-attributes (just v ∷ ps) ((k , _) ∷ as) = (k , v) ∷ patch-attributes ps as

patch : Patch → Node → Node
patch-children : Children → List Node → List Node
patch-each : List Patch → List Node → List Node

patch keep n = n
patch (set-text s) _ = text s
patch (replace n) _ = n
patch (update ps cs) (element t as ns) =
  element t (patch-attributes ps as) (patch-children cs ns)
patch (update _ _) (text s) = text s

patch-children (each-child ps) ns = patch-each ps ns
patch-children (set-children ns) _ = ns

patch-each [] ns = ns
patch-each (_ ∷ _) [] = []
patch-each (p ∷ ps) (n ∷ ns) = patch p n ∷ patch-each ps ns
