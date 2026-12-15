{-# OPTIONS --safe --without-K #-}

module hir_dump where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)

open import hir_output public using
  (Fits; empty; emit; budget; render; preserve-order
  ; zero-budget-rejects-nonempty; _≤_; z≤n; s≤s; total; emit-all
  ; cong; sym; trans; +-zero; +-suc; +-assoc; ≤-refl; ≤-trans; ≡-≤
  ; ≤-plus; ⊥; fits; refuses; Σ′; pair; plus-≤; emit-sound; emit-complete)

data Precedence : Set where
  arrow application projection : Precedence

group : (outside own : Precedence) → Bool
group arrow own = false
group application arrow = true
group application application = false
group application projection = false
group projection arrow = true
group projection application = true
group projection projection = false

arrow-operand-is-grouped : group application arrow ≡ true
arrow-operand-is-grouped = refl

arrow-body-admits-arrow : group arrow arrow ≡ false
arrow-body-admits-arrow = refl

application-admits-left-application : group application application ≡ false
application-admits-left-application = refl

right-application-is-grouped : group projection application ≡ true
right-application-is-grouped = refl

-- hir_output models ordered, bounded emission. Native tests exercise the
-- checked arena, name assignment, textual encoding, and exact output limits.
-- The precedence table models grouping decisions before text emission.

-- `group` compares precedences with OCaml's structural `>` on
-- `Arrow | Application | Projection`, which orders constructors by
-- declaration; the table above is that comparison. Text encoding and the
-- node and depth limits are not modelled.

open import Agda.Builtin.Nat using (_+_; _-_) renaming (_<_ to _<ᵇ_)

-- `group outer own` is `outer > own` on the constructor order.
rank : Precedence → Nat
rank arrow = 0
rank application = 1
rank projection = 2

group-rank : ∀ outer own → group outer own ≡ (rank own <ᵇ rank outer)
group-rank arrow arrow = refl
group-rank arrow application = refl
group-rank arrow projection = refl
group-rank application arrow = refl
group-rank application application = refl
group-rank application projection = refl
group-rank projection arrow = refl
group-rank projection application = refl
group-rank projection projection = refl

------------------------------------------------------------------------
-- The precedence printer is unambiguous

-- `term` in `hir_dump.ml` prints a core term with parentheses only where
-- `group` asks for them. This section proves that the printed tokens
-- determine the term: a grammar that reads the dump relates the printed
-- tokens of a term to that term (`roundtrip`), and the grammar is
-- deterministic (`det-arrow`). So two terms that print alike are equal
-- (`print-injective`).
--
-- Tokens stand for the printed lexemes: `atom` for a variable, global,
-- constructor, metavariable, or literal; `opening` and `closing` for the
-- parentheses of a group or an explicit binder; `name` for a binder's
-- name; `colon`, `to` (→), `lambda` (λ); and `dot i` for a projection
-- `.[f, i]`. A λ prints as `λ (x) → body`, a Π as `(x : A) → B`, an
-- application as the function at application precedence followed by the
-- argument at projection precedence, and a projection as the record at
-- projection precedence followed by its field.
--
-- The model assumes the text splits into these tokens: names and atoms
-- are single tokens without parentheses. It omits implicit and instance
-- binders, irrelevance marks, sorts, and values. This is a specification
-- of the printer's grouping, not a proof about `hir_dump.ml`; the snapshot
-- tests check its bytes.
module RoundTrip where
  data Term : Set where
    var : Nat → Term
    lam : Term → Term
    pi : Term → Term → Term
    app : Term → Term → Term
    proj : Term → Nat → Term

  data Tok : Set where
    atom : Nat → Tok
    opening closing name colon to lambda : Tok
    dot : Nat → Tok

  infixr 5 _++_

  _++_ : List Tok → List Tok → List Tok
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  ++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc [] ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (λ rest → x ∷ rest) (++-assoc xs ys zs)

  ++-[] : ∀ xs → xs ++ [] ≡ xs
  ++-[] [] = refl
  ++-[] (x ∷ xs) = cong (λ rest → x ∷ rest) (++-[] xs)

  grouped : Bool → List Tok → List Tok
  grouped true ts = opening ∷ (ts ++ closing ∷ [])
  grouped false ts = ts

  print : Precedence → Term → List Tok
  print outer (var k) = atom k ∷ []
  print outer (lam body) =
    grouped (group outer arrow)
      (lambda ∷ opening ∷ name ∷ closing ∷ to ∷ print arrow body)
  print outer (pi domain codomain) =
    grouped (group outer arrow)
      (opening ∷ name ∷ colon ∷ (print arrow domain ++
        closing ∷ to ∷ print arrow codomain))
  print outer (app fn argument) =
    grouped (group outer application)
      (print application fn ++ print projection argument)
  print outer (proj rec i) = print projection rec ++ dot i ∷ []

  -- What may follow an application: no argument or field can start there.
  data Stops : List Tok → Set where
    end : Stops []
    at-closing : ∀ {r} → Stops (closing ∷ r)
    at-name : ∀ {r} → Stops (name ∷ r)
    at-colon : ∀ {r} → Stops (colon ∷ r)
    at-to : ∀ {r} → Stops (to ∷ r)
    at-lambda : ∀ {r} → Stops (lambda ∷ r)

  -- What may follow a projection's record: no field.
  data NoDot : List Tok → Set where
    end : NoDot []
    at-atom : ∀ {k r} → NoDot (atom k ∷ r)
    at-opening : ∀ {r} → NoDot (opening ∷ r)
    at-closing : ∀ {r} → NoDot (closing ∷ r)
    at-name : ∀ {r} → NoDot (name ∷ r)
    at-colon : ∀ {r} → NoDot (colon ∷ r)
    at-to : ∀ {r} → NoDot (to ∷ r)
    at-lambda : ∀ {r} → NoDot (lambda ∷ r)

  stops-no-dot : ∀ {r} → Stops r → NoDot r
  stops-no-dot end = end
  stops-no-dot at-closing = at-closing
  stops-no-dot at-name = at-name
  stops-no-dot at-colon = at-colon
  stops-no-dot at-to = at-to
  stops-no-dot at-lambda = at-lambda

  -- The grammar. `Arrow ts t r` reads t at arrow precedence from ts and
  -- leaves r; `Spine h ts t r` continues an application whose function so
  -- far is h; `Fields a ts t r` continues projections from a.
  mutual
    data Arrow : List Tok → Term → List Tok → Set where
      lamʳ : ∀ {ts b r} → Arrow ts b r →
        Arrow (lambda ∷ opening ∷ name ∷ closing ∷ to ∷ ts) (lam b) r
      piʳ : ∀ {ts ts′ d c r} → Arrow ts d (closing ∷ to ∷ ts′) → Arrow ts′ c r →
        Arrow (opening ∷ name ∷ colon ∷ ts) (pi d c) r
      appʳ : ∀ {ts t r} → App ts t r → Arrow ts t r

    data App : List Tok → Term → List Tok → Set where
      spineʳ : ∀ {ts h r₀ t r} → Proj ts h r₀ → Spine h r₀ t r → App ts t r

    data Spine : Term → List Tok → Term → List Tok → Set where
      stopʳ : ∀ {h r} → Stops r → Spine h r h r
      moreʳ : ∀ {h ts a r₁ t r} → Proj ts a r₁ → Spine (app h a) r₁ t r → Spine h ts t r

    data Proj : List Tok → Term → List Tok → Set where
      projʳ : ∀ {ts a r₀ t r} → Atom ts a r₀ → Fields a r₀ t r → Proj ts t r

    data Fields : Term → List Tok → Term → List Tok → Set where
      noneʳ : ∀ {a r} → NoDot r → Fields a r a r
      fieldʳ : ∀ {a i r₀ t r} → Fields (proj a i) r₀ t r → Fields a (dot i ∷ r₀) t r

    data Atom : List Tok → Term → List Tok → Set where
      varʳ : ∀ {k r} → Atom (atom k ∷ r) (var k) r
      groupʳ : ∀ {ts t r} → Arrow ts t (closing ∷ r) → Atom (opening ∷ ts) t r

  -- Printing produces a reading of the term.
  transport : ∀ {ts ts′ t r} → ts ≡ ts′ → Arrow ts′ t r → Arrow ts t r
  transport refl a = a

  transport-proj : ∀ {ts ts′ t r} → ts ≡ ts′ → Proj ts′ t r → Proj ts t r
  transport-proj refl a = a

  transport-app : ∀ {ts ts′ t r} → ts ≡ ts′ → App ts′ t r → App ts t r
  transport-app refl a = a

  mutual
    -- An argument or record starts with an atom or a parenthesis.
    proj-no-dot : ∀ a r → NoDot (print projection a ++ r)
    proj-no-dot (var k) r = at-atom
    proj-no-dot (lam b) r = at-opening
    proj-no-dot (pi d c) r = at-opening
    proj-no-dot (app f a) r = at-opening
    proj-no-dot (proj t i) r =
      no-dot-≡ (++-assoc (print projection t) (dot i ∷ []) r)
        (proj-no-dot t (dot i ∷ r))

    no-dot-≡ : ∀ {ts ts′} → ts ≡ ts′ → NoDot ts′ → NoDot ts
    no-dot-≡ refl n = n

  mutual
    arrow-reads : ∀ t r → Stops r → Arrow (print arrow t ++ r) t r
    arrow-reads (var k) r s = appʳ (spineʳ (projʳ varʳ (noneʳ (stops-no-dot s))) (stopʳ s))
    arrow-reads (lam b) r s = lamʳ (arrow-reads b r s)
    arrow-reads (pi d c) r s =
      transport
        (cong (λ ts → opening ∷ name ∷ colon ∷ ts)
          (++-assoc (print arrow d) (closing ∷ to ∷ print arrow c) r))
        (piʳ (arrow-reads d (closing ∷ to ∷ (print arrow c ++ r)) at-closing)
          (arrow-reads c r s))
    arrow-reads (app f a) r s =
      appʳ (transport-app
        (++-assoc (print application f) (print projection a) r)
        (app-reads f (print projection a ++ r) (proj-no-dot a r)
          (moreʳ (proj-reads a r a r (noneʳ (stops-no-dot s))) (stopʳ s))))
    arrow-reads (proj t i) r s =
      appʳ (spineʳ
        (transport-proj (++-assoc (print projection t) (dot i ∷ []) r)
          (proj-reads t (dot i ∷ r) (proj t i) r (fieldʳ (noneʳ (stops-no-dot s)))))
        (stopʳ s))

    -- Reading an application continues with whatever spine follows it.
    app-reads : ∀ t r → NoDot r → ∀ {u r′} → Spine t r u r′ →
      App (print application t ++ r) u r′
    app-reads (app f a) r n k =
      transport-app (++-assoc (print application f) (print projection a) r)
        (app-reads f (print projection a ++ r) (proj-no-dot a r)
          (moreʳ (proj-reads a r a r (noneʳ n)) k))
    app-reads (var k) r n c = spineʳ (proj-reads (var k) r (var k) r (noneʳ n)) c
    app-reads (lam b) r n c = spineʳ (proj-reads (lam b) r (lam b) r (noneʳ n)) c
    app-reads (pi d e) r n c = spineʳ (proj-reads (pi d e) r (pi d e) r (noneʳ n)) c
    app-reads (proj t i) r n c =
      spineʳ (proj-reads (proj t i) r (proj t i) r (noneʳ n)) c

    -- Reading a record continues with whatever fields follow it.
    proj-reads : ∀ t r u r′ → Fields t r u r′ → Proj (print projection t ++ r) u r′
    proj-reads (var k) r u r′ f = projʳ varʳ f
    proj-reads (lam b) r u r′ f =
      projʳ (groupʳ (transport
        (++-assoc (lambda ∷ opening ∷ name ∷ closing ∷ to ∷ print arrow b) (closing ∷ []) r)
        (lamʳ (arrow-reads b (closing ∷ r) at-closing)))) f
    proj-reads (pi d c) r u r′ f =
      projʳ (groupʳ (transport
        (++-assoc (opening ∷ name ∷ colon ∷ (print arrow d ++ closing ∷ to ∷ print arrow c))
          (closing ∷ []) r)
        (arrow-reads (pi d c) (closing ∷ r) at-closing))) f
    proj-reads (app g a) r u r′ f =
      projʳ (groupʳ (transport
        (++-assoc (print application g ++ print projection a) (closing ∷ []) r)
        (arrow-reads (app g a) (closing ∷ r) at-closing))) f
    proj-reads (proj t i) r u r′ f =
      transport-proj (++-assoc (print projection t) (dot i ∷ []) r)
        (proj-reads t (dot i ∷ r) u r′ (fieldʳ f))

  -- The grammar reads each token list in at most one way.
  data Both (A B : Set) : Set where
    both : A → B → Both A B

  ⊥-elim : {A : Set} → ⊥ → A
  ⊥-elim ()

  stops-proj : ∀ {ts a r} → Stops ts → Proj ts a r → ⊥
  stops-proj () (projʳ varʳ _)
  stops-proj () (projʳ (groupʳ _) _)

  -- No reading at arrow precedence starts with a binder's name, so a
  -- parenthesis followed by a name opens a Π, not a group.
  arrow-name : ∀ {ts t r} → Arrow (name ∷ ts) t r → ⊥
  arrow-name (appʳ (spineʳ (projʳ () _) _))

  mutual
    det-arrow : ∀ {ts t t′ r r′} → Arrow ts t r → Arrow ts t′ r′ → Both (t ≡ t′) (r ≡ r′)
    det-arrow (lamʳ a) (lamʳ b) with det-arrow a b
    ... | both refl refl = both refl refl
    det-arrow (lamʳ _) (appʳ (spineʳ (projʳ () _) _))
    det-arrow (piʳ d c) (piʳ d′ c′) with det-arrow d d′
    ... | both refl refl with det-arrow c c′
    ...   | both refl refl = both refl refl
    det-arrow (piʳ _ _) (appʳ (spineʳ (projʳ (groupʳ g) _) _)) = ⊥-elim (arrow-name g)
    det-arrow (appʳ (spineʳ (projʳ () _) _)) (lamʳ _)
    det-arrow (appʳ (spineʳ (projʳ (groupʳ g) _) _)) (piʳ _ _) = ⊥-elim (arrow-name g)
    det-arrow (appʳ a) (appʳ b) = det-app a b

    det-app : ∀ {ts t t′ r r′} → App ts t r → App ts t′ r′ → Both (t ≡ t′) (r ≡ r′)
    det-app (spineʳ p k) (spineʳ q l) with det-proj p q
    ... | both refl refl = det-spine k l

    det-spine : ∀ {h ts t t′ r r′} → Spine h ts t r → Spine h ts t′ r′ →
      Both (t ≡ t′) (r ≡ r′)
    det-spine (stopʳ _) (stopʳ _) = both refl refl
    det-spine (stopʳ s) (moreʳ p _) = ⊥-elim (stops-proj s p)
    det-spine (moreʳ p _) (stopʳ s) = ⊥-elim (stops-proj s p)
    det-spine (moreʳ p k) (moreʳ q l) with det-proj p q
    ... | both refl refl = det-spine k l

    det-proj : ∀ {ts t t′ r r′} → Proj ts t r → Proj ts t′ r′ → Both (t ≡ t′) (r ≡ r′)
    det-proj (projʳ a f) (projʳ b g) with det-atom a b
    ... | both refl refl = det-fields f g

    det-fields : ∀ {a ts t t′ r r′} → Fields a ts t r → Fields a ts t′ r′ →
      Both (t ≡ t′) (r ≡ r′)
    det-fields (noneʳ _) (noneʳ _) = both refl refl
    det-fields (noneʳ ()) (fieldʳ _)
    det-fields (fieldʳ _) (noneʳ ())
    det-fields (fieldʳ f) (fieldʳ g) = det-fields f g

    det-atom : ∀ {ts t t′ r r′} → Atom ts t r → Atom ts t′ r′ → Both (t ≡ t′) (r ≡ r′)
    det-atom varʳ varʳ = both refl refl
    det-atom (groupʳ a) (groupʳ b) with det-arrow a b
    ... | both refl refl = both refl refl

  -- Printing then reading gives the term back …
  roundtrip : ∀ t → Arrow (print arrow t ++ []) t []
  roundtrip t = arrow-reads t [] end

  -- … and two terms that print alike, with what follows them, are equal.
  unambiguous : ∀ t u r s → Stops r → Stops s →
    print arrow t ++ r ≡ print arrow u ++ s → Both (t ≡ u) (r ≡ s)
  unambiguous t u r s sr ss same =
    det-arrow (arrow-reads t r sr) (transport same (arrow-reads u s ss))

  print-injective : ∀ t u → print arrow t ≡ print arrow u → t ≡ u
  print-injective t u same with unambiguous t u [] [] end end
    (cong (λ ts → ts ++ []) same)
  ... | both equal _ = equal

  -- `λ x → f x` and `(λ x → f) x` print differently, the second grouped.
  _ : print arrow (lam (app (var 1) (var 0))) ≡
      lambda ∷ opening ∷ name ∷ closing ∷ to ∷ atom 1 ∷ atom 0 ∷ []
  _ = refl

  _ : print arrow (app (lam (var 1)) (var 0)) ≡
      opening ∷ lambda ∷ opening ∷ name ∷ closing ∷ to ∷ atom 1 ∷ closing ∷ atom 0 ∷ []
  _ = refl
