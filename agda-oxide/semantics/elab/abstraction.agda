{-# OPTIONS --safe --without-K #-}

module abstraction where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import abstraction_terms public
  using (Term; var; □; _·_; _∧_; _≟_; generalize; plug; ==-sound; ≟-sound;
         Closed; var′; _·′_; sym; plug-generalize)

select-inferred : ℕ → ℕ
select-inferred n = select n
  where
  select : ℕ → _
  select m with m == zero
  ... | true = zero
  ... | false = m

selected-value : select-inferred 3 ≡ 3
selected-value = refl

fold : (ℕ → ℕ → ℕ) → List ℕ → ℕ
fold f [] = zero
fold f (x ∷ xs) = f x (fold f xs)

-- The rewritten expression carries the eta-expanded function in the
-- equality proof and the bare function in the target.
rewrite-expanded : (f : ℕ → ℕ → ℕ) (xs : List ℕ) (k : ℕ) →
  fold (λ x y → f x y) xs ≡ k → suc (fold f xs) ≡ suc k
rewrite-expanded f xs k equal rewrite equal = refl

------------------------------------------------------------------------
-- Variables whose types mention the scrutinee are retyped

-- `with e` abstracts e in the goal and also in the type of every variable
-- of the clause whose type mentions e; those variables are bound again,
-- after the fresh variable, with the abstracted type. A variable that kept
-- its old type would no longer be related to the fresh variable that the
-- with-clauses match on. The model below works on the term language above
-- and a context given as a list of closed variable types. It proves that
-- the abstracted type of a variable mentions the fresh variable exactly
-- when the variable's type contains e (`retyped-iff`), that such a
-- variable's abstracted type differs from its old one (`stale-differs`),
-- and that instantiating the fresh variable with e restores every type of
-- the context (`plug-context`). Dependency order among the retyped
-- variables, binders inside types, and conversion up to reduction are not
-- modelled; this is a specification of the rule, not a proof about
-- `abstraction.ml`.

-- e occurs in t.
data Sub (e : Term) : Term → Set where
  here : Sub e e
  left : ∀ {a b} → Sub e a → Sub e (a · b)
  right : ∀ {a b} → Sub e b → Sub e (a · b)

-- t mentions the fresh variable.
data Holes : Term → Set where
  hole : Holes □
  in-left : ∀ {a b} → Holes a → Holes (a · b)
  in-right : ∀ {a b} → Holes b → Holes (a · b)

data Never : Set where

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

≟-refl : ∀ t → (t ≟ t) ≡ true
≟-refl (var n) = ==-refl n
≟-refl □ = refl
≟-refl (a · b) rewrite ≟-refl a = ≟-refl b

closed-no-holes : ∀ {t} → Closed t → Holes t → Never
closed-no-holes (var′ n) ()
closed-no-holes (ca ·′ cb) (in-left h) = closed-no-holes ca h
closed-no-holes (ca ·′ cb) (in-right h) = closed-no-holes cb h

chain : ∀ {x y z : Bool} → x ≡ y → x ≡ z → y ≡ z
chain refl q = q

-- An occurrence of e becomes the fresh variable …
occurs-retyped : ∀ e t → Closed t → Sub e t → Holes (generalize e t)
occurs-retyped e (var n) (var′ .n) here rewrite ==-refl n = hole
occurs-retyped e (a · b) (ca ·′ cb) inside with (a · b) ≟ e in same
... | true = hole
occurs-retyped e (a · b) (ca ·′ cb) here | false with chain (≟-refl (a · b)) same
... | ()
occurs-retyped e (a · b) (ca ·′ cb) (left inside) | false = in-left (occurs-retyped e a ca inside)
occurs-retyped e (a · b) (ca ·′ cb) (right inside) | false = in-right (occurs-retyped e b cb inside)

-- … and the fresh variable appears only where e occurred.
retyped-occurs : ∀ e t → Closed t → Holes (generalize e t) → Sub e t
retyped-occurs e (var n) (var′ .n) holes with var n ≟ e in same
retyped-occurs e (var n) (var′ .n) holes | true rewrite ≟-sound (var n) e same = here
retyped-occurs e (var n) (var′ .n) () | false
retyped-occurs e (a · b) (ca ·′ cb) holes with (a · b) ≟ e in same
retyped-occurs e (a · b) (ca ·′ cb) holes | true rewrite ≟-sound (a · b) e same = here
retyped-occurs e (a · b) (ca ·′ cb) (in-left h) | false = left (retyped-occurs e a ca h)
retyped-occurs e (a · b) (ca ·′ cb) (in-right h) | false = right (retyped-occurs e b cb h)

record _⇔_ (A B : Set) : Set where
  constructor equivalent
  field
    to : A → B
    from : B → A

-- So exactly the variables whose types contain e must be bound again.
retyped-iff : ∀ e t → Closed t → Sub e t ⇔ Holes (generalize e t)
retyped-iff e t c = equivalent (occurs-retyped e t c) (retyped-occurs e t c)

-- Keeping such a variable's old type is not the abstraction.
stale-differs : ∀ e t → Closed t → Sub e t → generalize e t ≡ t → Never
stale-differs e t c inside same = closed-no-holes c (transport same (occurs-retyped e t c inside))
  where
  transport : ∀ {u v} → u ≡ v → Holes u → Holes v
  transport refl h = h

-- A context of variable types, each closed.
data AllClosed : List Term → Set where
  [] : AllClosed []
  _∷_ : ∀ {t ts} → Closed t → AllClosed ts → AllClosed (t ∷ ts)

map : (Term → Term) → List Term → List Term
map f [] = []
map f (t ∷ ts) = f t ∷ map f ts

-- Instantiating the helper's fresh variable with e restores the context.
plug-context : ∀ e ts → AllClosed ts → map (plug e) (map (generalize e) ts) ≡ ts
plug-context e [] [] = refl
plug-context e (t ∷ ts) (c ∷ cs) rewrite plug-generalize e t c | plug-context e ts cs = refl

-- A constructor field that is a pattern variable is an alias of that
-- variable, so it reads the variable's entry in the abstracted context
-- rather than the type its position had in the parent clause. Putting e
-- back gives it the parent type, as `plug-context` does for the variables.
-- Forced positions keep their parent types; the executable cases check that
-- a name written there still agrees.
infix 4 _∋_↦_

data _∋_↦_ : List Term → ℕ → Term → Set where
  top : ∀ {t ts} → t ∷ ts ∋ zero ↦ t
  pop : ∀ {s t ts n} → ts ∋ n ↦ t → s ∷ ts ∋ suc n ↦ t

alias-type : ∀ e {ts n t} → ts ∋ n ↦ t → map (generalize e) ts ∋ n ↦ generalize e t
alias-type e top = top
alias-type e (pop found) = pop (alias-type e found)

closed-entry : ∀ {ts n t} → AllClosed ts → ts ∋ n ↦ t → Closed t
closed-entry (c ∷ _) top = c
closed-entry (_ ∷ cs) (pop found) = closed-entry cs found

alias-restores : ∀ e {ts n t} → AllClosed ts → ts ∋ n ↦ t →
  plug e (generalize e t) ≡ t
alias-restores e cs found = plug-generalize e _ (closed-entry cs found)

------------------------------------------------------------------------
-- Irrelevant with-expressions

-- For one irrelevant item, a reference to its placeholder anywhere in a
-- generated type is grounds for rejection. Include the goal among the
-- types to check. A witness gives the offending index in the original
-- list and a path to the expression in the type at that index.
data Dependency (e : Term) (ts : List Term) : Set where
  at-index : ∀ {n t} → ts ∋ n ↦ t → Sub e t → Dependency e ts

_∨_ : Bool → Bool → Bool
true ∨ b = true
false ∨ b = b

mentions : Term → Bool
mentions (var _) = false
mentions □ = true
mentions (a · b) = mentions a ∨ mentions b

reject : List Term → Bool
reject [] = false
reject (t ∷ ts) = mentions t ∨ reject ts

mentions-hole : ∀ t → mentions t ≡ true → Holes t
mentions-hole □ p = hole
mentions-hole (a · b) p with mentions a in h
... | true = in-left (mentions-hole a h)
... | false = in-right (mentions-hole b p)

hole-mentioned : ∀ {t} → Holes t → mentions t ≡ true
hole-mentioned hole = refl
hole-mentioned (in-left h) rewrite hole-mentioned h = refl
hole-mentioned (in-right {a} h) with mentions a
... | true = refl
... | false = hole-mentioned h

reject-witness : ∀ e ts → AllClosed ts →
  reject (map (generalize e) ts) ≡ true → Dependency e ts
reject-witness e [] [] ()
reject-witness e (t ∷ ts) (c ∷ cs) p with mentions (generalize e t) in h
... | true = at-index top (retyped-occurs e t c (mentions-hole _ h))
... | false with reject-witness e ts cs p
...   | at-index found sub = at-index (pop found) sub

reject-entry : ∀ {ts n t} → ts ∋ n ↦ t → Holes t → reject ts ≡ true
reject-entry top h rewrite hole-mentioned h = refl
reject-entry (pop {s} found) h with mentions s
... | true = refl
... | false = reject-entry found h

reject-iff : ∀ e ts → AllClosed ts →
  (reject (map (generalize e) ts) ≡ true) ⇔ Dependency e ts
reject-iff e ts cs = equivalent (reject-witness e ts cs) from-dependency
  where
  from-dependency : Dependency e ts → reject (map (generalize e) ts) ≡ true
  from-dependency (at-index found sub) =
    reject-entry (alias-type e found) (occurs-retyped e _ (closed-entry cs found) sub)

-- For an accepted list even an arbitrary replacement has no effect.
plug-unused : ∀ x t → mentions t ≡ false → plug x t ≡ t
plug-unused x (var n) p = refl
plug-unused x (a · b) p with mentions a in h
... | false rewrite plug-unused x a h | plug-unused x b p = refl

plug-accepted : ∀ x ts → reject ts ≡ false → map (plug x) ts ≡ ts
plug-accepted x [] p = refl
plug-accepted x (t ∷ ts) p with mentions t in h
... | false rewrite plug-unused x t h | plug-accepted x ts p = refl

-- In particular, acceptance preserves every original type verbatim.
accepted-unchanged : ∀ e ts → AllClosed ts →
  reject (map (generalize e) ts) ≡ false → map (generalize e) ts ≡ ts
accepted-unchanged e ts cs p =
  same (plug-accepted e (map (generalize e) ts) p) (plug-context e ts cs)
  where
  same : ∀ {xs ys zs : List Term} → xs ≡ ys → xs ≡ zs → ys ≡ zs
  same refl q = q

closed-unused : ∀ {t} → Closed t → mentions t ≡ false
closed-unused (var′ _) = refl
closed-unused (ca ·′ cb) rewrite closed-unused ca = closed-unused cb

closed-accepted : ∀ {ts} → AllClosed ts → reject ts ≡ false
closed-accepted [] = refl
closed-accepted (c ∷ cs) rewrite closed-unused c = closed-accepted cs

accepted-iff : ∀ e ts → AllClosed ts →
  (reject (map (generalize e) ts) ≡ false) ⇔ (map (generalize e) ts ≡ ts)
accepted-iff e ts cs = equivalent (accepted-unchanged e ts cs) unchanged-accepted
  where
  unchanged-accepted : map (generalize e) ts ≡ ts → reject (map (generalize e) ts) ≡ false
  unchanged-accepted same rewrite same = closed-accepted cs
