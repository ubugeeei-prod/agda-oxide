{-# OPTIONS --safe --without-K #-}
module recursion where

-- A model of the pattern walk in recursion.ml. A left-hand side is the
-- defined name applied to argument patterns; a pattern is a variable, a
-- parenthesized constructor application, or a dot pattern. The walk keeps
-- the names it meets under a constructor.
--
-- The proofs show that every kept name occurs strictly under a
-- constructor of some argument, so a bare variable argument is never
-- kept, and that every variable under a constructor is kept. They do not
-- cover the parser, the search that resolves the names in its context,
-- or the termination checker, which decides every recursive call.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

data Pattern : Set where
  var : Nat → Pattern
  con : List Pattern → Pattern
  dot : Pattern

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ right = right
(x ∷ left) ++ right = x ∷ (left ++ right)

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data Either (A B : Set) : Set where
  left  : A → Either A B
  right : B → Either A B

split : ∀ {A : Set} {x : A} xs ys → x ∈ (xs ++ ys) → Either (x ∈ xs) (x ∈ ys)
split [] ys inside = right inside
split (x ∷ xs) ys here = left here
split (y ∷ xs) ys (there inside) with split xs ys inside
... | left found = left (there found)
... | right found = right found

inject-left : ∀ {A : Set} {x : A} xs ys → x ∈ xs → x ∈ (xs ++ ys)
inject-left (x ∷ xs) ys here = here
inject-left (y ∷ xs) ys (there inside) = there (inject-left xs ys inside)

inject-right : ∀ {A : Set} {x : A} xs ys → x ∈ ys → x ∈ (xs ++ ys)
inject-right [] ys inside = inside
inject-right (y ∷ xs) ys inside = there (inject-right xs ys inside)

------------------------------------------------------------------------
-- The walk, as `pattern` and `of_clause`

collect : Bool → Pattern → List Nat
collects : List Pattern → List Nat

collect true (var n) = n ∷ []
collect false (var n) = []
collect under (con ps) = collects ps
collect under dot = []

collects [] = []
collects (p ∷ ps) = collect true p ++ collects ps

smaller : List Pattern → List Nat
smaller [] = []
smaller (p ∷ ps) = collect false p ++ smaller ps

------------------------------------------------------------------------
-- Where a variable occurs

-- `Occurs n p`: the variable n occurs anywhere in p.
data Occurs (n : Nat) : Pattern → Set
data OccursIn (n : Nat) : List Pattern → Set

data Occurs n where
  var : Occurs n (var n)
  con : ∀ {ps} → OccursIn n ps → Occurs n (con ps)

data OccursIn n where
  here  : ∀ {p ps} → Occurs n p → OccursIn n (p ∷ ps)
  there : ∀ {p ps} → OccursIn n ps → OccursIn n (p ∷ ps)

-- `Under n p`: n occurs strictly under a constructor of p.
data Under (n : Nat) : Pattern → Set where
  con : ∀ {ps} → OccursIn n ps → Under n (con ps)

-- `UnderSome n ps`: under a constructor of one of the arguments.
data UnderSome (n : Nat) : List Pattern → Set where
  here  : ∀ {p ps} → Under n p → UnderSome n (p ∷ ps)
  there : ∀ {p ps} → UnderSome n ps → UnderSome n (p ∷ ps)

------------------------------------------------------------------------
-- Every kept name is under a constructor

occurs-collect : ∀ {n} p → n ∈ collect true p → Occurs n p
occurs-collects : ∀ {n} ps → n ∈ collects ps → OccursIn n ps

occurs-collect (var n) here = var
occurs-collect (var n) (there ())
occurs-collect (con ps) inside = con (occurs-collects ps inside)
occurs-collect dot ()

occurs-collects [] ()
occurs-collects (p ∷ ps) inside with split (collect true p) (collects ps) inside
... | left found = here (occurs-collect p found)
... | right found = there (occurs-collects ps found)

under-collect : ∀ {n} p → n ∈ collect false p → Under n p
under-collect (var n) ()
under-collect (con ps) inside = con (occurs-collects ps inside)
under-collect dot ()

sound : ∀ {n} ps → n ∈ smaller ps → UnderSome n ps
sound [] ()
sound (p ∷ ps) inside with split (collect false p) (smaller ps) inside
... | left found = here (under-collect p found)
... | right found = there (sound ps found)

-- A bare variable argument is never smaller.
bare : ∀ n → smaller (var n ∷ []) ≡ []
bare n = refl

------------------------------------------------------------------------
-- Every variable under a constructor is kept

collect-occurs : ∀ {n} p → Occurs n p → n ∈ collect true p
collects-occurs : ∀ {n} ps → OccursIn n ps → n ∈ collects ps

collect-occurs (var n) var = here
collect-occurs (con ps) (con inside) = collects-occurs ps inside

collects-occurs (p ∷ ps) (here found) =
  inject-left (collect true p) (collects ps) (collect-occurs p found)
collects-occurs (p ∷ ps) (there found) =
  inject-right (collect true p) (collects ps) (collects-occurs ps found)

complete : ∀ {n} ps → UnderSome n ps → n ∈ smaller ps
complete (con qs ∷ ps) (here (con inside)) =
  inject-left (collects qs) (smaller ps) (collects-occurs qs inside)
complete (p ∷ ps) (there found) =
  inject-right (collect false p) (smaller ps) (complete ps found)
