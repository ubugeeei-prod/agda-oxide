{-# OPTIONS --safe --without-K #-}

-- Generations of asynchronous work, after the Composed Async RFC
-- (vuejs/rfcs#822).
--
-- A Suspense boundary reads two asynchronous values derived from one
-- source. Every change of the source starts a new generation, and each
-- request carries the generation that started it. Only results of the
-- latest generation are accepted, and the boundary commits the two values
-- together once both results of that generation have arrived. Until then
-- it keeps showing what it committed before, or its fallback on the first
-- load. Proved here: a stale result changes nothing (`no-stale-commit`),
-- a committed pair is made of the two results of one generation
-- (`no-mixed-commit`), a refetch keeps the committed tree (`refetch-keeps`),
-- and a submit cannot start while one is in flight (`no-double-submit`).
module ui.generation where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl; sym; trans; cong)
open import prelude.list using (List; []; _∷_; Any; here; there; _∈_)
open import prelude.logic using (_×_; _,_; ¬_; ⊥-elim; _⊎_; inj₁; inj₂)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using
  (ℕ; zero; suc; _==ℕ_; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-step; ¬1+n≤n)

------------------------------------------------------------------------
-- Natural-number tests

==-sound : ∀ m n → (m ==ℕ n) ≡ true → m ≡ n
==-sound zero zero _ = refl
==-sound zero (suc n) ()
==-sound (suc m) zero ()
==-sound (suc m) (suc n) eq = cong suc (==-sound m n eq)

<-==-false : ∀ {m n} → m < n → (m ==ℕ n) ≡ false
<-==-false {zero} {suc zero} _ = refl
<-==-false {zero} {suc (suc n)} _ = refl
<-==-false {suc m} {suc n} (s≤s m<n) = <-==-false m<n

------------------------------------------------------------------------
-- A boundary over two asynchronous values

module _ {A B : Set} where

  record Boundary : Set where
    constructor boundary
    field
      -- The latest generation of the source.
      generation : ℕ
      -- The results of that generation received so far.
      left : Maybe A
      right : Maybe B
      -- What the boundary shows: a generation and its two values, or
      -- nothing, in which case it shows its fallback.
      shown : Maybe (ℕ × A × B)

  open Boundary public using (generation; left; right; shown)

  data Event : Set where
    changed : Event
    left-done : ℕ → A → Event
    right-done : ℕ → B → Event

  initial : Boundary
  initial = boundary zero nothing nothing nothing

  -- Commit when both results of the current generation are in.
  commit-pair : ℕ → Maybe A → Maybe B → Maybe (ℕ × A × B) → Maybe (ℕ × A × B)
  commit-pair g (just a) (just b) _ = just (g , a , b)
  commit-pair g nothing _ sh = sh
  commit-pair g (just _) nothing sh = sh

  accept-left : Bool → A → Boundary → Boundary
  accept-left true a (boundary g _ r sh) =
    boundary g (just a) r (commit-pair g (just a) r sh)
  accept-left false _ s = s

  accept-right : Bool → B → Boundary → Boundary
  accept-right true b (boundary g l _ sh) =
    boundary g l (just b) (commit-pair g l (just b) sh)
  accept-right false _ s = s

  step : Boundary → Event → Boundary
  step (boundary g _ _ sh) changed = boundary (suc g) nothing nothing sh
  step s (left-done g a) = accept-left (g ==ℕ generation s) a s
  step s (right-done g b) = accept-right (g ==ℕ generation s) b s

  -- The state after a trace of events, the latest event first.
  run : List Event → Boundary
  run [] = initial
  run (e ∷ es) = step (run es) e

  ----------------------------------------------------------------------
  -- Stale results and refetches

  -- A result of an older generation changes nothing.
  no-stale-commit : ∀ s g → g < generation s →
    (∀ a → step s (left-done g a) ≡ s) × (∀ b → step s (right-done g b) ≡ s)
  no-stale-commit s g old =
    (λ a → cong (λ t → accept-left t a s) (<-==-false old)) ,
    (λ b → cong (λ t → accept-right t b s) (<-==-false old))

  -- A new generation keeps the committed tree visible until it commits.
  refetch-keeps : ∀ s → shown (step s changed) ≡ shown s
  refetch-keeps (boundary _ _ _ _) = refl

  -- The first load shows the fallback.
  first-load : shown initial ≡ nothing
  first-load = refl

  ----------------------------------------------------------------------
  -- Commits are made of one generation's results

  record Traced (s : Boundary) (es : List Event) : Set where
    field
      left-traced : ∀ {a} → left s ≡ just a → left-done (generation s) a ∈ es
      right-traced : ∀ {b} → right s ≡ just b → right-done (generation s) b ∈ es
      shown-traced : ∀ {g a b} → shown s ≡ just (g , a , b) →
        (left-done g a ∈ es) × (right-done g b ∈ es)
      shown-behind : ∀ {g a b} → shown s ≡ just (g , a , b) → g ≤ generation s

  later : ∀ {s es} (e : Event) → Traced s es → Traced s (e ∷ es)
  later {s} {es} e t = record
    { left-traced = λ eq → there (Traced.left-traced t eq)
    ; right-traced = λ eq → there (Traced.right-traced t eq)
    ; shown-traced = λ eq → pair (Traced.shown-traced t eq)
    ; shown-behind = Traced.shown-behind t
    }
    where
    pair : ∀ {x y : Event} → x ∈ es × y ∈ es → x ∈ (e ∷ es) × y ∈ (e ∷ es)
    pair (i , j) = there i , there j

  just-injective : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  -- The cases of a commit: both results are in, or nothing changed.
  committed : ∀ g l r sh {g′ a b} → commit-pair g l r sh ≡ just (g′ , a , b) →
    (l ≡ just a × r ≡ just b × g ≡ g′) ⊎ sh ≡ just (g′ , a , b)
  committed g (just a) (just b) sh refl = inj₁ (refl , refl , refl)
  committed g nothing r sh eq = inj₂ eq
  committed g (just _) nothing sh eq = inj₂ eq

  left-step : ∀ g₀ l r sh es g a (β : Bool) → (g ==ℕ g₀) ≡ β →
    Traced (boundary g₀ l r sh) es →
    Traced (accept-left β a (boundary g₀ l r sh)) (left-done g a ∷ es)
  left-step g₀ l r sh es g a false _ t = later (left-done g a) t
  left-step g₀ l r sh es g a true eq t with ==-sound g g₀ eq
  ... | refl = record
    { left-traced = λ { refl → here refl }
    ; right-traced = λ eq′ → there (Traced.right-traced t eq′)
    ; shown-traced = shown′
    ; shown-behind = behind
    }
    where
    shown′ : ∀ {g′ a′ b} → commit-pair g (just a) r sh ≡ just (g′ , a′ , b) →
      (left-done g′ a′ ∈ (left-done g a ∷ es)) ×
      (right-done g′ b ∈ (left-done g a ∷ es))
    shown′ eq′ with committed g (just a) r sh eq′
    ... | inj₁ (refl , r≡ , refl) = here refl , there (Traced.right-traced t r≡)
    ... | inj₂ old with Traced.shown-traced t old
    ...   | i , j = there i , there j
    behind : ∀ {g′ a′ b} → commit-pair g (just a) r sh ≡ just (g′ , a′ , b) →
      g′ ≤ g
    behind eq′ with committed g (just a) r sh eq′
    ... | inj₁ (_ , _ , refl) = ≤-refl
    ... | inj₂ old = Traced.shown-behind t old

  right-step : ∀ g₀ l r sh es g b (β : Bool) → (g ==ℕ g₀) ≡ β →
    Traced (boundary g₀ l r sh) es →
    Traced (accept-right β b (boundary g₀ l r sh)) (right-done g b ∷ es)
  right-step g₀ l r sh es g b false _ t = later (right-done g b) t
  right-step g₀ l r sh es g b true eq t with ==-sound g g₀ eq
  ... | refl = record
    { left-traced = λ eq′ → there (Traced.left-traced t eq′)
    ; right-traced = λ { refl → here refl }
    ; shown-traced = shown′
    ; shown-behind = behind
    }
    where
    shown′ : ∀ {g′ a b′} → commit-pair g l (just b) sh ≡ just (g′ , a , b′) →
      (left-done g′ a ∈ (right-done g b ∷ es)) ×
      (right-done g′ b′ ∈ (right-done g b ∷ es))
    shown′ eq′ with committed g l (just b) sh eq′
    ... | inj₁ (l≡ , refl , refl) = there (Traced.left-traced t l≡) , here refl
    ... | inj₂ old with Traced.shown-traced t old
    ...   | i , j = there i , there j
    behind : ∀ {g′ a b′} → commit-pair g l (just b) sh ≡ just (g′ , a , b′) →
      g′ ≤ g
    behind eq′ with committed g l (just b) sh eq′
    ... | inj₁ (_ , _ , refl) = ≤-refl
    ... | inj₂ old = Traced.shown-behind t old

  traced-step : ∀ s es e → Traced s es → Traced (step s e) (e ∷ es)
  traced-step (boundary g l r sh) es changed t = record
    { left-traced = λ ()
    ; right-traced = λ ()
    ; shown-traced = λ eq → there′ (Traced.shown-traced t eq)
    ; shown-behind = λ eq → ≤-step (Traced.shown-behind t eq)
    }
    where
    there′ : ∀ {x y} → x ∈ es × y ∈ es → x ∈ (changed ∷ es) × y ∈ (changed ∷ es)
    there′ (i , j) = there i , there j
  traced-step (boundary g₀ l r sh) es (left-done g a) t =
    left-step g₀ l r sh es g a (g ==ℕ g₀) refl t
  traced-step (boundary g₀ l r sh) es (right-done g b) t =
    right-step g₀ l r sh es g b (g ==ℕ g₀) refl t

  traced : ∀ es → Traced (run es) es
  traced [] = record
    { left-traced = λ ()
    ; right-traced = λ ()
    ; shown-traced = λ ()
    ; shown-behind = λ ()
    }
  traced (e ∷ es) = traced-step (run es) es e (traced es)

  -- Whatever the order of events, a committed pair consists of the two
  -- results of one generation: no mix of a new value and an old one.
  no-mixed-commit : ∀ es {g a b} → shown (run es) ≡ just (g , a , b) →
    (left-done g a ∈ es) × (right-done g b ∈ es)
  no-mixed-commit es = Traced.shown-traced (traced es)

  -- A committed generation is never ahead of the source.
  commit-behind : ∀ es {g a b} → shown (run es) ≡ just (g , a , b) →
    g ≤ generation (run es)
  commit-behind es = Traced.shown-behind (traced es)

------------------------------------------------------------------------
-- Submissions

data Submit : Set where
  idle : Submit
  submitting : ℕ → Submit

record Form : Set where
  constructor form
  field
    state : Submit
    -- How many requests have been sent; the next request's id.
    issued : ℕ

open Form public using (state; issued)

data Input : Set where
  press : Input
  settled : ℕ → Input

finish : Bool → Form → Form
finish true (form _ n) = form idle n
finish false f = f

react : Form → Input → Form
react (form idle n) press = form (submitting n) (suc n)
react (form (submitting k) n) press = form (submitting k) n
react (form idle n) (settled _) = form idle n
react (form (submitting k) n) (settled j) = finish (j ==ℕ k) (form (submitting k) n)

data Submitting : Form → Set where
  in-flight : ∀ {k n} → Submitting (form (submitting k) n)

-- A press sends a request.
CanSubmit : Form → Set
CanSubmit f = issued (react f press) ≡ suc (issued f)

-- While a request is in flight, pressing again sends nothing.
no-double-submit : ∀ f → Submitting f → ¬ CanSubmit f
no-double-submit (form (submitting k) n) in-flight same = ¬1+n≤n (≤-of same)
  where
  ≤-of : ∀ {m} → m ≡ suc m → suc m ≤ m
  ≤-of {m} eq = subst-≤ eq ≤-refl
    where
    subst-≤ : ∀ {x y} → x ≡ y → suc m ≤ y → suc m ≤ x
    subst-≤ refl p = p

------------------------------------------------------------------------
-- A run: a name (left) and an avatar (right) for user 1, then for user 2

private
  trace : List (Event {A = ℕ} {B = ℕ})
  trace =
    left-done 0 20 ∷          -- a late, stale name of the first user
    left-done 1 21 ∷          -- the second user's name
    changed ∷                 -- the second user is selected
    right-done 0 10 ∷         -- the first user's avatar
    left-done 0 11 ∷ []       -- the first user's name

  -- The first generation committed both of its results; the second has
  -- only its name so far, so the boundary still shows the first user.
  shows-first : shown (run trace) ≡ just (0 , 11 , 10)
  shows-first = refl

  finished : shown (run (right-done 1 22 ∷ trace)) ≡ just (1 , 21 , 22)
  finished = refl
