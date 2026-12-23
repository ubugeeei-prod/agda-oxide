{-# OPTIONS --safe --without-K #-}

module shared_visits where

open import Agda.Builtin.Equality using (_≡_; refl)

-- What a walk collects from a term whose subtrees are shared. A lookup may
-- miss any number of opportunities for reuse. A hit needs a completed visit,
-- after which the collection holds everything in the subtree.
module _ (Name : Set) where

  data Tree : Set where
    leaf : Name → Tree
    app : Tree → Tree → Tree

  data _∈_ (name : Name) : Tree → Set where
    here : name ∈ leaf name
    left : ∀ {fn argument} → name ∈ fn → name ∈ app fn argument
    right : ∀ {fn argument} → name ∈ argument → name ∈ app fn argument

  Collection : Set₁
  Collection = Name → Set

  Covers : Collection → Tree → Set
  Covers found tree = ∀ {name} → name ∈ tree → found name

  data Visit : Tree → Collection → Collection → Set₁ where
    record-name : ∀ {name} {before after : Collection} →
      (∀ {other} → before other → after other) → after name →
      Visit (leaf name) before after
    descend : ∀ {fn argument before between after} →
      Visit fn before between → Visit argument between after →
      Visit (app fn argument) before after
    reuse : ∀ {tree found} → Covers found tree → Visit tree found found

  -- A walk never loses what it has already collected.
  keeps : ∀ {tree before after} → Visit tree before after →
    ∀ {name} → before name → after name
  keeps (record-name kept _) found = kept found
  keeps (descend first second) found = keeps second (keeps first found)
  keeps (reuse _) found = found

  -- Skipping completed subtrees loses nothing.
  covers : ∀ {tree before after} → Visit tree before after → Covers after tree
  covers (record-name _ new) here = new
  covers (descend first second) (left found) = keeps second (covers first found)
  covers (descend first second) (right found) = covers second found
  covers (reuse complete) found = complete found
