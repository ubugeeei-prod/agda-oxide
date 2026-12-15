{-# OPTIONS --safe --without-K #-}

module positivity_scan where

open import Agda.Builtin.Equality using (_≡_; refl)
open import positivity_graph using (module Semiring)

------------------------------------------------------------------------
-- Starting values, POLARITY words, and sized indices
------------------------------------------------------------------------

-- Decision 0635 gives the occurrence graph three more inputs, each a label
-- that `positivity.ml` puts on an edge before any type is read:
--
-- * the starting value of a definition's own edges (`guarding`):
--   `GuardPos` for a datatype, whose constructors guard, and `StrictPos`
--   for a record or a function. An index starts at `Mixed`, but a first
--   index of type `Size` starts as a parameter does (upstream's
--   `sizeIndex`);
-- * the occurrence of a `POLARITY` word (`occurrence_of_word`, upstream's
--   `parsePolarity`): `_` is `Unused`, `++` is `StrictPos`, `+` is
--   `JustPos`, `-` is `JustNeg`, and `*` and an unknown word are `Mixed`;
-- * after a group is checked, the stored occurrences of a datatype whose
--   first index is a covariant `Size` (`sized_occurrences`, upstream's
--   `sizePolarity`): the index becomes `JustPos` and the later indices
--   `Mixed`.
--
-- This section proves what each input does to the verdict. A starting
-- value never changes whether a walk is bad. An index makes every walk
-- through it bad, and a sized index does not. A postulate whose word is
-- `_` hides the walk, `++` keeps it as it is, and every other word makes
-- it bad. `-` under `-` is `JustPos`, which is still bad. After
-- `sizePolarity`, a walk through the size index or a later index is bad.
-- These are specification proofs about the labels as written here, which
-- mirror `positivity.ml` and `declaration_warnings.ml` by inspection; they
-- are not a refinement proof of either.
module Inputs where
  open Semiring
    using (Occ; Mixed; Just-neg; Just-pos; Strict-pos; Guard-pos; Unused;
           times; times-identity; T; tt; used; bad; ⇔ᵇ-sound; _⇔ᵇ_; _⇒_; ⇒-elim; every-sound)
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_)

  -- Starting values.
  data Kind : Set where
    datatype record′ function : Kind

  start : Kind → Occ
  start datatype = Guard-pos
  start record′ = Strict-pos
  start function = Strict-pos

  cong-bad : ∀ {a b} → a ≡ b → bad a ≡ bad b
  cong-bad refl = refl

  -- Under a used label, a starting value keeps the verdict.
  start-neutral : ∀ k o → T (used o) → bad (times (start k) o) ≡ bad o
  start-neutral datatype o u =
    ⇔ᵇ-sound (bad (times Guard-pos o)) (bad o)
      (⇒-elim (used o) _
        (every-sound (λ o → used o ⇒ (bad (times Guard-pos o) ⇔ᵇ bad o)) tt o) u)
  start-neutral record′ o _ = cong-bad (times-identity o)
  start-neutral function o _ = cong-bad (times-identity o)

  -- A starting value is itself good.
  start-good : ∀ k → bad (start k) ≡ false
  start-good datatype = refl
  start-good record′ = refl
  start-good function = refl

  -- Arguments of a definition.
  data Argument : Set where
    parameter index sized-index : Argument

  argument-start : Kind → Argument → Occ
  argument-start k parameter = start k
  argument-start k sized-index = start k
  argument-start k index = Mixed

  -- A sized index starts as a parameter does.
  sized-as-parameter : ∀ k → argument-start k sized-index ≡ argument-start k parameter
  sized-as-parameter k = refl

  -- Every used walk through an index is bad.
  index-bad : ∀ k o → T (used o) → bad (times (argument-start k index) o) ≡ true
  index-bad k o u =
    ⇔ᵇ-sound (bad (times Mixed o)) true
      (⇒-elim (used o) _ (every-sound (λ o → used o ⇒ (bad (times Mixed o) ⇔ᵇ true)) tt o) u)

  -- POLARITY words.
  data Word : Set where
    underscore plusplus plus′ minus star : Word
    unknown : Word

  word : Word → Occ
  word underscore = Unused
  word plusplus = Strict-pos
  word plus′ = Just-pos
  word minus = Just-neg
  word star = Mixed
  word unknown = Mixed

  -- `_` hides every walk through the argument.
  underscore-hides : ∀ o → times (word underscore) o ≡ Unused
  underscore-hides o = refl

  -- `++` keeps the walk as it is.
  plusplus-keeps : ∀ o → times (word plusplus) o ≡ o
  plusplus-keeps o = times-identity o

  -- Every other word makes a used walk bad.
  weak : Word → Bool
  weak underscore = false
  weak plusplus = false
  weak _ = true

  weak-bad : ∀ w o → T (weak w) → T (used o) → bad (times (word w) o) ≡ true
  weak-bad plus′ o _ u =
    ⇔ᵇ-sound (bad (times Just-pos o)) true
      (⇒-elim (used o) _ (every-sound (λ o → used o ⇒ (bad (times Just-pos o) ⇔ᵇ true)) tt o) u)
  weak-bad minus o _ u =
    ⇔ᵇ-sound (bad (times Just-neg o)) true
      (⇒-elim (used o) _ (every-sound (λ o → used o ⇒ (bad (times Just-neg o) ⇔ᵇ true)) tt o) u)
  weak-bad star o _ u = index-bad datatype o u
  weak-bad unknown o _ u = index-bad datatype o u

  -- An unknown word reads as `*`.
  unknown-is-star : word unknown ≡ word star
  unknown-is-star = refl

  -- `-` under `-` is `JustPos`: positive, but not strictly.
  minus-minus : times (word minus) (word minus) ≡ Just-pos
  minus-minus = refl

  minus-minus-bad : bad (times (word minus) (word minus)) ≡ true
  minus-minus-bad = refl

  -- Upstream's `sizePolarity` side effect on the stored occurrences of a
  -- datatype with `p` parameters: the index after them becomes `JustPos`
  -- and every later one `Mixed`.
  mixed-all : List Occ → List Occ
  mixed-all [] = []
  mixed-all (_ ∷ os) = Mixed ∷ mixed-all os

  sized-update : Nat → List Occ → List Occ
  sized-update _ [] = []
  sized-update zero (_ ∷ later) = Just-pos ∷ mixed-all later
  sized-update (suc p) (o ∷ os) = o ∷ sized-update p os

  length : List Occ → Nat
  length [] = zero
  length (_ ∷ os) = suc (length os)

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  mixed-all-length : ∀ os → length (mixed-all os) ≡ length os
  mixed-all-length [] = refl
  mixed-all-length (_ ∷ os) = cong-suc (mixed-all-length os)

  sized-update-length : ∀ p os → length (sized-update p os) ≡ length os
  sized-update-length _ [] = refl
  sized-update-length zero (_ ∷ later) = cong-suc (mixed-all-length later)
  sized-update-length (suc p) (o ∷ os) = cong-suc (sized-update-length p os)

  -- Position lookup, with `Unused` past the end, as for an argument the
  -- stored array does not cover.
  at : List Occ → Nat → Occ
  at [] _ = Unused
  at (o ∷ _) zero = o
  at (_ ∷ os) (suc n) = at os n

  -- The parameters keep their occurrences.
  sized-keeps : ∀ p os n → T (n < p) → at (sized-update p os) n ≡ at os n
  sized-keeps p [] n _ = refl
  sized-keeps (suc p) (o ∷ os) zero _ = refl
  sized-keeps (suc p) (o ∷ os) (suc n) h = sized-keeps p os n h

  -- The size index becomes `JustPos`, so a used walk through it is bad.
  sized-index-just-pos : ∀ p os → T (used (at os p)) → at (sized-update p os) p ≡ Just-pos
  sized-index-just-pos p [] ()
  sized-index-just-pos zero (o ∷ os) _ = refl
  sized-index-just-pos (suc p) (o ∷ os) u = sized-index-just-pos p os u

  bad-through : ∀ {a} b o → a ≡ b → bad (times b o) ≡ true → bad (times a o) ≡ true
  bad-through b o refl h = h

  sized-index-bad : ∀ p os o → T (used (at os p)) → T (used o) →
    bad (times (at (sized-update p os) p) o) ≡ true
  sized-index-bad p os o u uo =
    bad-through Just-pos o (sized-index-just-pos p os u) (weak-bad plus′ o tt uo)

  -- Every later index becomes `Mixed`, so a used walk through it is bad.
  mixed-all-at : ∀ os n → T (used (at os n)) → at (mixed-all os) n ≡ Mixed
  mixed-all-at [] n ()
  mixed-all-at (_ ∷ os) zero _ = refl
  mixed-all-at (_ ∷ os) (suc n) u = mixed-all-at os n u

  later-mixed : ∀ p os n → T (used (at os (suc (p + n)))) →
    at (sized-update p os) (suc (p + n)) ≡ Mixed
  later-mixed p [] n ()
  later-mixed zero (_ ∷ later) n u = mixed-all-at later n u
  later-mixed (suc p) (o ∷ os) n u = later-mixed p os n u

  sized-later-bad : ∀ p os n o → T (used (at os (suc (p + n)))) → T (used o) →
    bad (times (at (sized-update p os) (suc (p + n))) o) ≡ true
  sized-later-bad p os n o u uo =
    bad-through Mixed o (later-mixed p os n u) (index-bad datatype o uo)

------------------------------------------------------------------------
-- Cubical occurrence sources (decision 0745)

-- Work one parameter at a time. A label summarizes the walks from one
-- source to this parameter. The enclosing use acts by multiplication.
module CubicalSources where
  open Semiring
    using (Occ; Mixed; Just-neg; Just-pos; Strict-pos; Guard-pos; Unused;
           times; plus; sum; used; bad; any; distrib; bad-plus; plus-comm; _∨ᵇ_; _∧_)
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  through : Occ → Occ → Bool
  through use source = bad (times use source)

  alternatives : ∀ use a b →
    through use (plus a b) ≡ (through use a ∨ᵇ through use b)
  alternatives use a b rewrite distrib use a b = bad-plus (times use a) (times use b)

  -- Both path boundaries contribute in addition to the written fields.
  -- This is the unindexed rule. The target family adds no field.
  path : Occ → Occ → Occ → Occ
  path fields l r = plus fields (plus l r)

  path-bad : ∀ use fields l r → through use (path fields l r) ≡
    (through use fields ∨ᵇ (through use l ∨ᵇ through use r))
  path-bad use fields l r
    rewrite alternatives use fields (plus l r) | alternatives use l r = refl

  swap-boundaries : ∀ fields l r → path fields l r ≡ path fields r l
  swap-boundaries fields l r rewrite plus-comm l r = refl

  -- A constructor followed by IApply retains its arguments, both
  -- endpoints and the interval expression under the enclosing use.
  applied : Occ → Occ → Occ → Occ → Occ
  applied args l r i = plus args (plus l (plus r i))

  applied-bad : ∀ use args l r i → through use (applied args l r i) ≡
    (through use args ∨ᵇ (through use l ∨ᵇ (through use r ∨ᵇ through use i)))
  applied-bad use args l r i
    rewrite alternatives use args (plus l (plus r i))
          | alternatives use l (plus r i)
          | alternatives use r i = refl

  -- Summarize a parameter in the defining module. Cubical index
  -- transport adds the index domains as generated fields.
  indexed : Bool → Occ → List Occ → Occ
  indexed false fields domains = fields
  indexed true fields domains = plus fields (sum domains)

  -- To the left of an arrow any used occurrence suffices for rejection.
  negative : ∀ o → through Just-neg o ≡ used o
  negative Mixed = refl
  negative Just-neg = refl
  negative Just-pos = refl
  negative Strict-pos = refl
  negative Guard-pos = refl
  negative Unused = refl

  negative-domains : ∀ ds → through Just-neg (sum ds) ≡ any used ds
  negative-domains [] = refl
  negative-domains (d ∷ ds)
    rewrite alternatives Just-neg d (sum ds) | negative d | negative-domains ds = refl

  no-extra : ∀ b → (b ∨ᵇ false) ≡ b
  no-extra false = refl
  no-extra true = refl

  negative-indexed : ∀ enabled fields ds →
    through Just-neg (indexed enabled fields ds) ≡
    (used fields ∨ᵇ (enabled ∧ any used ds))
  negative-indexed false fields ds rewrite no-extra (used fields) = negative fields
  negative-indexed true fields ds
    rewrite alternatives Just-neg fields (sum ds) | negative fields | negative-domains ds = refl
