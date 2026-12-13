{-# OPTIONS --safe --without-K #-}

module session where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Matching the indices lets a relation on a single fibre consume both
-- second projections. It does not identify the projections themselves.
module RefinedPair {I : Set} {A : I → Set}
                   (R : {i j : I} → A i → A j → Set)
                   (g : {i : I} {x y : A i} → R {i} {i} x y → R {i} {i} x y) where
  open import Agda.Builtin.Sigma using (Σ; fst; snd)

  preserve : {x y : Σ I A} → fst x ≡ fst y → R (snd x) (snd y) → R (snd x) (snd y)
  preserve refl p = g p

-- A block records the names it has declared. Declaring a name twice in one
-- block is an error, so the record never holds a duplicate.

infix 4 _∈ᵇ_

_∈ᵇ_ : ℕ → List ℕ → Bool
x ∈ᵇ [] = false
x ∈ᵇ (y ∷ ys) with x == y
... | true = true
... | false = x ∈ᵇ ys

declare : ℕ → List ℕ → Maybe (List ℕ)
declare x xs with x ∈ᵇ xs
... | true = nothing
... | false = just (x ∷ xs)

data Unique : List ℕ → Set where
  [] : Unique []
  _∷_ : ∀ {x xs} → (x ∈ᵇ xs) ≡ false → Unique xs → Unique (x ∷ xs)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- A successful declaration keeps the record duplicate-free.
declare-unique : ∀ x xs ys → Unique xs → declare x xs ≡ just ys → Unique ys
declare-unique x xs ys unique p with x ∈ᵇ xs in fresh
declare-unique x xs .(x ∷ xs) unique refl | false = fresh ∷ unique

-- A name that is already declared is refused.
declare-duplicate : ∀ x xs → (x ∈ᵇ xs) ≡ true → declare x xs ≡ nothing
declare-duplicate x xs p rewrite p = refl

-- A fresh name is accepted and recorded.
declare-fresh : ∀ x xs → (x ∈ᵇ xs) ≡ false → declare x xs ≡ just (x ∷ xs)
declare-fresh x xs p rewrite p = refl

-- After a declaration the name is known, so declaring it again fails.
∈ᵇ-head : ∀ x xs → (x ∈ᵇ (x ∷ xs)) ≡ true
∈ᵇ-head x xs rewrite ==-refl x = refl

redeclare : ∀ x xs → declare x (x ∷ xs) ≡ nothing
redeclare x xs = declare-duplicate x (x ∷ xs) (∈ᵇ-head x xs)

-- A name may also be taken where the block stands: declared in a block around
-- it, or brought in by opening a module. What the name stands for there
-- decides whether a declaration may take it. The scope itself is not modeled;
-- a lookup in it is the `Maybe Kind` below.

infixr 5 _∨_

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

¬ᵇ_ : Bool → Bool
¬ᵇ true = false
¬ᵇ false = true

-- What a name stands for, and what a declaration makes it stand for.
data Kind : Set where
  defines constructs projects : Kind

-- Constructors may share a name, and so may fields.
shares : Kind → Kind → Bool
shares constructs constructs = true
shares projects projects = true
shares _ _ = false

shared : Maybe Kind → Kind → Bool
shared nothing _ = false
shared (just found) naming = shares found naming

-- A name in scope is in the way, except inside a let, which may shadow it.
taken : Bool → Maybe Kind → Bool
taken _ nothing = false
taken inside-let (just _) = ¬ᵇ inside-let

-- Whether a declaration may take a name that stands for `found` where it is
-- written, and that its own block has `declared` or not.
admits : Bool → Maybe Kind → Bool → Kind → Bool
admits inside-let found declared naming =
  shared found naming ∨ ¬ᵇ (taken inside-let found ∨ declared)

∨-false : ∀ b → b ∨ false ≡ b
∨-false true = refl
∨-false false = refl

∨-true : ∀ b → b ∨ true ≡ true
∨-true true = refl
∨-true false = refl

-- A name that stands for nothing and is new to the block is admitted.
admits-free : ∀ inside-let naming → admits inside-let nothing false naming ≡ true
admits-free inside-let naming = refl

-- Outside a let, a name in scope is admitted exactly when it is shared.
admits-outside : ∀ found declared naming →
  admits false (just found) declared naming ≡ shares found naming
admits-outside found declared naming = ∨-false (shares found naming)

-- Nothing takes the name of a definition,
definition-refuses : ∀ declared naming →
  admits false (just defines) declared naming ≡ false
definition-refuses declared naming = refl

-- and a definition takes no name that is in scope.
definition-refused : ∀ found declared →
  admits false (just found) declared defines ≡ false
definition-refused defines declared = refl
definition-refused constructs declared = refl
definition-refused projects declared = refl

-- Only names of one kind are shared, whichever came first.
shares-same : ∀ a b → shares a b ≡ true → a ≡ b
shares-same constructs constructs refl = refl
shares-same projects projects refl = refl

shares-sym : ∀ a b → shares a b ≡ shares b a
shares-sym defines defines = refl
shares-sym defines constructs = refl
shares-sym defines projects = refl
shares-sym constructs defines = refl
shares-sym constructs constructs = refl
shares-sym constructs projects = refl
shares-sym projects defines = refl
shares-sym projects constructs = refl
shares-sym projects projects = refl

-- Inside a let only what the let itself declared is in the way.
admits-let : ∀ found naming → admits true found false naming ≡ true
admits-let nothing naming = refl
admits-let (just found) naming = ∨-true (shares found naming)

refuses-let : ∀ naming → admits true nothing true naming ≡ false
refuses-let naming = refl

------------------------------------------------------------------------
-- Sealed definitions across modules

-- `Session.reveal` makes the sealed definitions agree with the current
-- scope: it withholds every shown definition that the scope may not see
-- (`conceal`), then discloses every withheld one that it may see. A seal is
-- shown or withheld; `shows` is the scope's verdict on it. Whatever an
-- earlier module disclosed, and in whatever state a checked import's
-- definitions arrive, after `reveal` exactly what the scope may see is
-- shown. So a cached module's sealed definitions are sealed for an importer
-- whose scope does not see them.

module Disclosure (Id : Set) (shows : Id → Bool) where

  State : Set
  State = Id → Bool

  and : Bool → Bool → Bool
  and true b = b
  and false _ = false

  -- Conceal keeps a definition shown only where the scope sees it.
  conceal : State → State
  conceal shown i = and (shown i) (shows i)

  -- Disclose shows each withheld definition that the scope sees.
  either : Bool → Bool → Bool
  either true _ = true
  either false b = b

  disclose : State → State
  disclose shown i = either (shown i) (shows i)

  reveal : State → State
  reveal shown = disclose (conceal shown)

  reveal-exact : ∀ shown i → reveal shown i ≡ shows i
  reveal-exact shown i with shown i | shows i
  ... | true | true = refl
  ... | true | false = refl
  ... | false | true = refl
  ... | false | false = refl

  -- So the result depends on the scope alone.
  history-free : ∀ shown shown′ i → reveal shown i ≡ reveal shown′ i
  history-free shown shown′ i with reveal shown i | reveal-exact shown i
                                  | reveal shown′ i | reveal-exact shown′ i
  ... | _ | refl | _ | refl = refl

-- Who may see an abstract definition. Agda's `treatAbstractly'` shows it to
-- the abstract scope of its module and of the module's submodules, compared
-- with `isLeChildModuleOf` on module names. Names are compared by their
-- identities, so a submodule is one declared inside the module, in the same
-- file. A top-level module `M.Child` checked from another file is not a
-- submodule of `M`, though its dotted name extends `M`'s.
--
-- A module is a top-level unit and a path of nested module names in it.
-- `dotted` is the name that agx's `within` compares as text.

module AbstractScope where

  data Name : Set where
    named : ℕ → Name

  same : Name → Name → Bool
  same (named a) (named b) = a == b

  prefix : List Name → List Name → Bool
  prefix [] _ = true
  prefix (_ ∷ _) [] = false
  prefix (a ∷ as) (b ∷ bs) with same a b
  ... | true = prefix as bs
  ... | false = false

  record Module : Set where
    constructor module-at
    field
      unit : ℕ
      top : List Name
      path : List Name

  open Module using (unit; top; path)

  append : List Name → List Name → List Name
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  dotted : Module → List Name
  dotted m = append (top m) (path m)

  -- Agda: the same unit, and the owner's path a prefix of the current one.
  sees : (current owner : Module) → Bool
  sees current owner with unit current == unit owner
  ... | true = prefix (path owner) (path current)
  ... | false = false

  -- agx's `within` when decision 0544 was written: the dotted names alone.
  sees-by-text : (current owner : Module) → Bool
  sees-by-text current owner = prefix (dotted owner) (dotted current)

  -- An importer checked from another unit never sees an abstract body.
  importer-sealed : ∀ current owner → (unit current == unit owner) ≡ false →
                    sees current owner ≡ false
  importer-sealed current owner p with unit current == unit owner
  importer-sealed current owner () | true
  ... | false = refl

  -- Within one unit the dotted names decide it, as the top name is shared.
  prefix-append : ∀ xs ys zs → prefix (append xs ys) (append xs zs) ≡ prefix ys zs
  prefix-append [] ys zs = refl
  prefix-append (named a ∷ xs) ys zs with a == a | ==-refl a
  ... | true | refl = prefix-append xs ys zs

  same-unit : ∀ u t p q → sees (module-at u t p) (module-at u t q) ≡
                          sees-by-text (module-at u t p) (module-at u t q)
  same-unit u t p q with u == u | ==-refl u
  ... | true | refl = sym (prefix-append t q p)
    where
    sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl

  -- Across units the text is not enough: `Sealed` (unit 0) and the separate
  -- top-level module `Sealed.Child` (unit 1).
  sealed : Module
  sealed = module-at 0 (named 0 ∷ []) []

  child : Module
  child = module-at 1 (named 0 ∷ named 1 ∷ []) []

  child-by-text : sees-by-text child sealed ≡ true
  child-by-text = refl

  child-sealed : sees child sealed ≡ false
  child-sealed = refl
