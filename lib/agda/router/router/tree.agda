{-# OPTIONS --safe --without-K #-}

-- A file-system router after the file routes of Next.js and SvelteKit.
--
-- Routes come from a tree of folders and page files: `index` adds no
-- segment, `[id]` is a parameter, `[...rest]` a catch-all, and any other
-- name a fixed segment. A tree is well formed when no two pages have the
-- same shape, which rules out `[id]` beside `[slug]` and `about` beside
-- `about/index`, the conflicts these routers reject at build time. Proved
-- here: two different pages of a well-formed tree have different shapes
-- (`unambiguous`), pages of one shape match the same paths
-- (`router.route.same-shape`), and the resolver returns a matching page
-- with its typed parameters (`resolve-sound`) whenever one exists
-- (`resolve-complete`). Among the matching pages it prefers fixed
-- segments to parameters and parameters to catch-alls.
module router.tree where

open import prelude.bool using (Bool; true; false; _∧_; not; ∧-true-left; ∧-true-right)
open import prelude.char using (Char)
open import prelude.decidable using (Dec; yes; no; DecEq; does)
open import prelude.equality using (_≡_; refl; sym; trans; cong)
open import prelude.list using
  (List; []; _∷_; _++_; map; concat-map; All; Any; here; there; _∈_; All-∈; ∈-map)
open import prelude.logic using (Σ; _×_; _,_; fst; snd; ¬_; ⊥-elim)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; to-list; from-list)
open import router.route using
  ( Segment; static; param; rest; Route; Params; Path; match; Kind; fixed
  ; one; many; shape; _≟ˢʰ_
  )

data Tree : Set where
  -- A page file, named without its extension.
  page : String → Tree
  folder : String → List Tree → Tree

------------------------------------------------------------------------
-- File names

strip-close : List Char → Maybe (List Char)
strip-close [] = nothing
strip-close (']' ∷ []) = just []
strip-close (c ∷ cs) = cons (strip-close cs)
  where
  cons : Maybe (List Char) → Maybe (List Char)
  cons (just ds) = just (c ∷ ds)
  cons nothing = nothing

bracketed : List Char → Maybe Segment
bracketed ('.' ∷ '.' ∷ '.' ∷ cs) = catch-all (strip-close cs)
  where
  catch-all : Maybe (List Char) → Maybe Segment
  catch-all (just ds) = just (rest (from-list ds))
  catch-all nothing = nothing
bracketed cs = parameter (strip-close cs)
  where
  parameter : Maybe (List Char) → Maybe Segment
  parameter (just ds) = just (param (from-list ds))
  parameter nothing = nothing

name-segments : String → List Segment
name-segments n = classify (to-list n)
  where
  fixed-name : Route
  fixed-name = static n ∷ []
  classify : List Char → Route
  classify ('i' ∷ 'n' ∷ 'd' ∷ 'e' ∷ 'x' ∷ []) = []
  classify ('[' ∷ cs) = from (bracketed cs)
    where
    from : Maybe Segment → Route
    from (just s) = s ∷ []
    from nothing = fixed-name
  classify _ = fixed-name

------------------------------------------------------------------------
-- Pages

record Page : Set where
  constructor at
  field
    route : Route
    -- The file's path in the tree.
    file : List String

open Page public using (route; file)

pages-at : Route → List String → Tree → List Page
pages-in : Route → List String → List Tree → List Page

pages-at pre dir (page n) = at (pre ++ name-segments n) (dir ++ n ∷ []) ∷ []
pages-at pre dir (folder n ts) = pages-in (pre ++ name-segments n) (dir ++ n ∷ []) ts

pages-in pre dir [] = []
pages-in pre dir (t ∷ ts) = pages-at pre dir t ++ pages-in pre dir ts

pages : List Tree → List Page
pages ts = pages-in [] [] ts

------------------------------------------------------------------------
-- Well-formed trees

data Distinct {A : Set} : List A → Set where
  [] : Distinct []
  _∷_ : ∀ {x xs} → All (λ y → ¬ (x ≡ y)) xs → Distinct xs → Distinct (x ∷ xs)

all-apart : ∀ {A : Set} → DecEq A → A → List A → Bool
all-apart eq x [] = true
all-apart eq x (y ∷ ys) = not (does (eq x y)) ∧ all-apart eq x ys

distinct? : ∀ {A : Set} → DecEq A → List A → Bool
distinct? eq [] = true
distinct? eq (x ∷ xs) = all-apart eq x xs ∧ distinct? eq xs

apart-sound : ∀ {A : Set} (eq : DecEq A) x ys → all-apart eq x ys ≡ true →
  All (λ y → ¬ (x ≡ y)) ys
apart-sound eq x [] _ = []
apart-sound eq x (y ∷ ys) ok =
  differ (eq x y) (∧-true-left _ ok) ∷
    apart-sound eq x ys (∧-true-right (not (does (eq x y))) ok)
  where
  differ : (d : Dec (x ≡ y)) → not (does d) ≡ true → ¬ (x ≡ y)
  differ (yes _) ()
  differ (no ne) _ = ne

distinct-sound : ∀ {A : Set} (eq : DecEq A) xs → distinct? eq xs ≡ true →
  Distinct xs
distinct-sound eq [] _ = []
distinct-sound eq (x ∷ xs) ok =
  apart-sound eq x xs (∧-true-left _ ok) ∷
    distinct-sound eq xs (∧-true-right (all-apart eq x xs) ok)

shape-of : Page → List Kind
shape-of p = shape (route p)

-- No two pages have the same shape.
WellFormed : List Tree → Set
WellFormed ts = Distinct (map shape-of (pages ts))

-- The check a build runs. A tree it accepts is well formed.
well-formed? : List Tree → Bool
well-formed? ts = distinct? _≟ˢʰ_ (map shape-of (pages ts))

well-formed-sound : ∀ ts → well-formed? ts ≡ true → WellFormed ts
well-formed-sound ts ok = distinct-sound _≟ˢʰ_ (map shape-of (pages ts)) ok

distinct-unique : ∀ {A K : Set} (f : A → K) {xs : List A} {x y : A} →
  Distinct (map f xs) → x ∈ xs → y ∈ xs → f x ≡ f y → x ≡ y
distinct-unique f _ (here refl) (here refl) _ = refl
distinct-unique f (apart ∷ _) (here refl) (there y∈) same =
  ⊥-elim (All-∈ apart (∈-map f y∈) same)
distinct-unique f (apart ∷ _) (there x∈) (here refl) same =
  ⊥-elim (All-∈ apart (∈-map f x∈) (sym same))
distinct-unique f (_ ∷ d) (there x∈) (there y∈) same =
  distinct-unique f d x∈ y∈ same

-- Matching is unambiguous: two different pages of a well-formed tree have
-- different shapes, so the preference order ranks them strictly.
unambiguous : ∀ ts → WellFormed ts → ∀ {p q} → p ∈ pages ts → q ∈ pages ts →
  ¬ (p ≡ q) → ¬ (shape-of p ≡ shape-of q)
unambiguous ts wf p∈ q∈ differ same = differ (distinct-unique shape-of wf p∈ q∈ same)

------------------------------------------------------------------------
-- Resolving a path

Match : Set
Match = Σ Page (λ p → Params (route p))

add-candidate : (p : Page) → Maybe (Params (route p)) → List Match → List Match
add-candidate p (just v) ms = (p , v) ∷ ms
add-candidate p nothing ms = ms

candidates : List Page → Path → List Match
candidates [] _ = []
candidates (p ∷ ps) xs = add-candidate p (match (route p) xs) (candidates ps xs)

-- Fixed segments before parameters, parameters before catch-alls.
rank : Kind → Kind → Bool
rank (fixed _) _ = true
rank one (fixed _) = false
rank one _ = true
rank many many = true
rank many _ = false

prefer : List Kind → List Kind → Bool
prefer [] _ = true
prefer (_ ∷ _) [] = false
prefer (k ∷ ks) (l ∷ ls) = before (rank k l) (rank l k)
  where
  before : Bool → Bool → Bool
  before true false = true
  before false true = false
  before _ _ = prefer ks ls

choose : Bool → Match → Match → Match
choose true m _ = m
choose false _ n = n

better : Match → Match → Match
better m n = choose (prefer (shape-of (fst m)) (shape-of (fst n))) m n

keep-best : Match → List Match → Match
keep-best m [] = m
keep-best m (n ∷ ns) = keep-best (better m n) ns

best : List Match → Maybe Match
best [] = nothing
best (m ∷ ms) = just (keep-best m ms)

resolve : List Tree → Path → Maybe Match
resolve ts xs = best (candidates (pages ts) xs)

------------------------------------------------------------------------
-- Soundness and completeness of the resolver

Matches : Path → Match → Set
Matches xs (p , v) = match (route p) xs ≡ just v

candidates-sound : ∀ ps xs → All (λ m → (fst m ∈ ps) × Matches xs m) (candidates ps xs)
candidates-sound [] xs = []
candidates-sound (p ∷ ps) xs = add (match (route p) xs) refl
  where
  shift : ∀ {ms} → All (λ m → (fst m ∈ ps) × Matches xs m) ms →
    All (λ m → (fst m ∈ (p ∷ ps)) × Matches xs m) ms
  shift [] = []
  shift ((i , ok) ∷ more) = (there i , ok) ∷ shift more
  add : (r : Maybe (Params (route p))) → match (route p) xs ≡ r →
    All (λ m → (fst m ∈ (p ∷ ps)) × Matches xs m)
      (add-candidate p r (candidates ps xs))
  add (just v) eq = (here refl , eq) ∷ shift (candidates-sound ps xs)
  add nothing _ = shift (candidates-sound ps xs)

choose-from : ∀ b m n {ns} → choose b m n ∈ (m ∷ n ∷ ns)
choose-from true m n = here refl
choose-from false m n = there (here refl)

kept : ∀ m ms → keep-best m ms ∈ (m ∷ ms)
kept m [] = here refl
kept m (n ∷ ns) = within (kept (better m n) ns)
  where
  within : keep-best (better m n) ns ∈ (better m n ∷ ns) →
    keep-best (better m n) ns ∈ (m ∷ n ∷ ns)
  within (here eq) = move eq (choose-from (prefer (shape-of (fst m)) (shape-of (fst n))) m n)
    where
    move : ∀ {x y} → x ≡ y → y ∈ (m ∷ n ∷ ns) → x ∈ (m ∷ n ∷ ns)
    move refl i = i
  within (there i) = there (there i)

-- The best candidate is one of the candidates.
best-from : ∀ ms {m} → best ms ≡ just m → m ∈ ms
best-from [] ()
best-from (m ∷ ms) refl = kept m ms

-- A resolved page belongs to the tree, and its parameters are the ones
-- its route declares, read from the path.
resolve-sound : ∀ ts xs {m} → resolve ts xs ≡ just m →
  (fst m ∈ pages ts) × Matches xs m
resolve-sound ts xs eq = All-∈ (candidates-sound (pages ts) xs) (best-from _ eq)

data NonEmpty {A : Set} : List A → Set where
  nonempty : ∀ {x xs} → NonEmpty (x ∷ xs)

candidates-complete : ∀ ps xs {p v} → p ∈ ps → match (route p) xs ≡ just v →
  NonEmpty (candidates ps xs)
candidates-complete (p ∷ ps) xs (here refl) eq = add (match (route p) xs) eq
  where
  add : ∀ {v} (r : Maybe (Params (route p))) → r ≡ just v →
    NonEmpty (add-candidate p r (candidates ps xs))
  add (just _) _ = nonempty
  add nothing ()
candidates-complete (p ∷ ps) xs (there i) eq = add (match (route p) xs)
  where
  add : (r : Maybe (Params (route p))) →
    NonEmpty (add-candidate p r (candidates ps xs))
  add (just _) = nonempty
  add nothing = candidates-complete ps xs i eq

-- If a page matches the path, the resolver finds a page.
resolve-complete : ∀ ts xs {p v} → p ∈ pages ts → match (route p) xs ≡ just v →
  Σ Match (λ m → resolve ts xs ≡ just m)
resolve-complete ts xs p∈ eq = found (candidates-complete (pages ts) xs p∈ eq)
  where
  found : ∀ {ms} → NonEmpty ms → Σ Match (λ m → best ms ≡ just m)
  found (nonempty {m} {ms}) = keep-best m ms , refl
