{-# OPTIONS --safe --without-K #-}

-- The DOM as the browser holds it: untyped elements, attributes and text,
-- and the structural patches that an update plan applies to it.
module ui.dom where

open import prelude.decidable using (Dec; yes; no; DecEq; map′)
open import prelude.equality using (_≡_; refl; cong)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (_×_; _,_; fst; snd)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _≟ˢ_)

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

------------------------------------------------------------------------
-- Equality of trees

private
  text-of : Node → String
  text-of (text s) = s
  text-of (element _ _ _) = ""

  tag-of : Node → String
  tag-of (text _) = ""
  tag-of (element t _ _) = t

  attributes-of : Node → List Attribute
  attributes-of (text _) = []
  attributes-of (element _ as _) = as

  children-of : Node → List Node
  children-of (text _) = []
  children-of (element _ _ ns) = ns

  head-or : ∀ {A : Set} → A → List A → A
  head-or d [] = d
  head-or _ (x ∷ _) = x

  tail-of : ∀ {A : Set} → List A → List A
  tail-of [] = []
  tail-of (_ ∷ xs) = xs

  value-of : Maybe String → String
  value-of nothing = ""
  value-of (just s) = s

  maybe-eq : DecEq (Maybe String)
  maybe-eq nothing nothing = yes refl
  maybe-eq nothing (just _) = no (λ ())
  maybe-eq (just _) nothing = no (λ ())
  maybe-eq (just s) (just t) = map′ (cong just) (cong value-of) (s ≟ˢ t)

  attribute-eq : DecEq Attribute
  attribute-eq (k , v) (k′ , v′) = pair (k ≟ˢ k′) (maybe-eq v v′)
    where
    pair : Dec (k ≡ k′) → Dec (v ≡ v′) → Dec ((k , v) ≡ (k′ , v′))
    pair (yes refl) (yes refl) = yes refl
    pair (yes _) (no ne) = no (λ eq → ne (cong snd eq))
    pair (no ne) _ = no (λ eq → ne (cong fst eq))

  list-eq : ∀ {A : Set} → DecEq A → DecEq (List A)
  list-eq eq [] [] = yes refl
  list-eq eq [] (_ ∷ _) = no (λ ())
  list-eq eq (_ ∷ _) [] = no (λ ())
  list-eq eq (x ∷ xs) (y ∷ ys) = cons (eq x y) (list-eq eq xs ys)
    where
    cons : Dec (x ≡ y) → Dec (xs ≡ ys) → Dec (x ∷ xs ≡ y ∷ ys)
    cons (yes refl) (yes refl) = yes refl
    cons (yes _) (no ne) = no (λ e → ne (cong tail-of e))
    cons (no ne) _ = no (λ e → ne (cong (head-or x) e))

infix 4 _≟ⁿ_ _≟ⁿˢ_

_≟ⁿ_ : DecEq Node
_≟ⁿˢ_ : DecEq (List Node)

text s ≟ⁿ text t = map′ (cong text) (cong text-of) (s ≟ˢ t)
text _ ≟ⁿ element _ _ _ = no (λ ())
element _ _ _ ≟ⁿ text _ = no (λ ())
element t as ns ≟ⁿ element t′ as′ ns′ =
  three (t ≟ˢ t′) (list-eq attribute-eq as as′) (ns ≟ⁿˢ ns′)
  where
  three : Dec (t ≡ t′) → Dec (as ≡ as′) → Dec (ns ≡ ns′) →
    Dec (element t as ns ≡ element t′ as′ ns′)
  three (yes refl) (yes refl) (yes refl) = yes refl
  three (yes _) (yes _) (no ne) = no (λ e → ne (cong children-of e))
  three (yes _) (no ne) _ = no (λ e → ne (cong attributes-of e))
  three (no ne) _ _ = no (λ e → ne (cong tag-of e))

[] ≟ⁿˢ [] = yes refl
[] ≟ⁿˢ (_ ∷ _) = no (λ ())
(_ ∷ _) ≟ⁿˢ [] = no (λ ())
(n ∷ ns) ≟ⁿˢ (m ∷ ms) = cons (n ≟ⁿ m) (ns ≟ⁿˢ ms)
  where
  cons : Dec (n ≡ m) → Dec (ns ≡ ms) → Dec (n ∷ ns ≡ m ∷ ms)
  cons (yes refl) (yes refl) = yes refl
  cons (yes _) (no ne) = no (λ e → ne (cong tail-of e))
  cons (no ne) _ = no (λ e → ne (cong (head-or n) e))
