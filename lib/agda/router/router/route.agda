{-# OPTIONS --safe --without-K #-}

-- Routes with typed parameters.
--
-- A route is a list of segments: a fixed name, a parameter that matches
-- one path segment, or a catch-all that matches the rest of the path. The
-- type of a route's parameters is computed from its segments, and
-- `match` returns a value of exactly that type, so a page receives the
-- parameters its file name declares and no others.
module router.route where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no; DecEq; map′)
open import prelude.equality using (_≡_; refl; cong)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; tt; _×_; _,_; ¬_)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _≟ˢ_)

data Segment : Set where
  static : String → Segment
  param : String → Segment
  rest : String → Segment

Route : Set
Route = List Segment

-- The parameters a route declares, in order.
Params : Route → Set
Params [] = ⊤
Params (static _ ∷ r) = Params r
Params (param _ ∷ r) = String × Params r
Params (rest _ ∷ r) = List String × Params r

-- A path is the list of its segments, as in `/users/7` ↦ users ∷ 7 ∷ [].
Path : Set
Path = List String

map-maybe : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
map-maybe f nothing = nothing
map-maybe f (just x) = just (f x)

-- A catch-all takes at least one segment, and only at the end of a route.
match : (r : Route) → Path → Maybe (Params r)
match-fixed : ∀ {s x : String} → Dec (s ≡ x) → (r : Route) → Path → Maybe (Params r)

match [] [] = just tt
match [] (_ ∷ _) = nothing
match (_ ∷ _) [] = nothing
match (static s ∷ r) (x ∷ xs) = match-fixed (s ≟ˢ x) r xs
match (param _ ∷ r) (x ∷ xs) = map-maybe (x ,_) (match r xs)
match (rest _ ∷ []) (x ∷ xs) = just ((x ∷ xs) , tt)
match (rest _ ∷ _ ∷ _) (_ ∷ _) = nothing

match-fixed (yes _) r xs = match r xs
match-fixed (no _) _ _ = nothing

------------------------------------------------------------------------
-- Shapes

-- A route without its parameter names. Two routes with one shape match
-- exactly the same paths.
data Kind : Set where
  fixed : String → Kind
  one many : Kind

shape : Route → List Kind
shape [] = []
shape (static s ∷ r) = fixed s ∷ shape r
shape (param _ ∷ r) = one ∷ shape r
shape (rest _ ∷ r) = many ∷ shape r

-- Whether a route matches a path, read from its shape alone.
accepts : List Kind → Path → Bool
accepts-fixed : ∀ {s x : String} → Dec (s ≡ x) → List Kind → Path → Bool

accepts [] [] = true
accepts [] (_ ∷ _) = false
accepts (_ ∷ _) [] = false
accepts (fixed s ∷ k) (x ∷ xs) = accepts-fixed (s ≟ˢ x) k xs
accepts (one ∷ k) (_ ∷ xs) = accepts k xs
accepts (many ∷ []) (_ ∷ _) = true
accepts (many ∷ _ ∷ _) (_ ∷ _) = false

accepts-fixed (yes _) k xs = accepts k xs
accepts-fixed (no _) _ _ = false

is-just : ∀ {A : Set} → Maybe A → Bool
is-just (just _) = true
is-just nothing = false

map-is-just : ∀ {A B : Set} (f : A → B) (m : Maybe A) →
  is-just (map-maybe f m) ≡ is-just m
map-is-just f nothing = refl
map-is-just f (just _) = refl

-- A route matches exactly the paths its shape accepts.
match-shape : ∀ r xs → is-just (match r xs) ≡ accepts (shape r) xs
match-shape [] [] = refl
match-shape [] (_ ∷ _) = refl
match-shape (static _ ∷ _) [] = refl
match-shape (param _ ∷ _) [] = refl
match-shape (rest _ ∷ _) [] = refl
match-shape (static s ∷ r) (x ∷ xs) = both (s ≟ˢ x)
  where
  both : (d : Dec (s ≡ x)) →
    is-just (match-fixed d r xs) ≡ accepts-fixed d (shape r) xs
  both (yes _) = match-shape r xs
  both (no _) = refl
match-shape (param _ ∷ r) (x ∷ xs) =
  prelude.equality.trans (map-is-just (x ,_) (match r xs)) (match-shape r xs)
match-shape (rest _ ∷ []) (_ ∷ _) = refl
match-shape (rest _ ∷ static _ ∷ _) (_ ∷ _) = refl
match-shape (rest _ ∷ param _ ∷ _) (_ ∷ _) = refl
match-shape (rest _ ∷ rest _ ∷ _) (_ ∷ _) = refl

-- Two routes of one shape match the same paths.
same-shape : ∀ r r′ → shape r ≡ shape r′ → ∀ xs →
  is-just (match r xs) ≡ is-just (match r′ xs)
same-shape r r′ eq xs =
  prelude.equality.trans (match-shape r xs)
    (prelude.equality.trans (cong (λ k → accepts k xs) eq)
      (prelude.equality.sym (match-shape r′ xs)))

------------------------------------------------------------------------
-- Equality of shapes

private
  name-of : Kind → String
  name-of (fixed s) = s
  name-of one = ""
  name-of many = ""

  head-or : Kind → List Kind → Kind
  head-or d [] = d
  head-or _ (k ∷ _) = k

  tail-of : List Kind → List Kind
  tail-of [] = []
  tail-of (_ ∷ ks) = ks

_≟ᵏ_ : DecEq Kind
fixed s ≟ᵏ fixed t = map′ (cong fixed) (cong name-of) (s ≟ˢ t)
fixed _ ≟ᵏ one = no (λ ())
fixed _ ≟ᵏ many = no (λ ())
one ≟ᵏ fixed _ = no (λ ())
one ≟ᵏ one = yes refl
one ≟ᵏ many = no (λ ())
many ≟ᵏ fixed _ = no (λ ())
many ≟ᵏ one = no (λ ())
many ≟ᵏ many = yes refl

_≟ˢʰ_ : DecEq (List Kind)
[] ≟ˢʰ [] = yes refl
[] ≟ˢʰ (_ ∷ _) = no (λ ())
(_ ∷ _) ≟ˢʰ [] = no (λ ())
(k ∷ ks) ≟ˢʰ (l ∷ ls) = cons (k ≟ᵏ l) (ks ≟ˢʰ ls)
  where
  cons : Dec (k ≡ l) → Dec (ks ≡ ls) → Dec (k ∷ ks ≡ l ∷ ls)
  cons (yes refl) (yes refl) = yes refl
  cons (yes _) (no ne) = no (λ e → ne (cong tail-of e))
  cons (no ne) _ = no (λ e → ne (cong (head-or k) e))
