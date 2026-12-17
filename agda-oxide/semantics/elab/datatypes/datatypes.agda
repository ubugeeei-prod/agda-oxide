{-# OPTIONS --safe --without-K #-}

module datatypes where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A constructor fits in its datatype's universe when every field does. The
-- checker compares one level, the maximum over the fields, with the
-- datatype's level; these are the same test.

infix 4 _≤ᵇ_

_≤ᵇ_ : ℕ → ℕ → Bool
zero ≤ᵇ n = true
suc m ≤ᵇ zero = false
suc m ≤ᵇ suc n = m ≤ᵇ n

infixl 6 _⊔_

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

-- Every field fits.
all-fit : List ℕ → ℕ → Bool
all-fit [] d = true
all-fit (ℓ ∷ ℓs) d = (ℓ ≤ᵇ d) ∧ all-fit ℓs d

-- The level of the whole constructor telescope.
maximum : List ℕ → ℕ
maximum [] = 0
maximum (ℓ ∷ ℓs) = ℓ ⊔ maximum ℓs

∧-true : ∀ b → b ∧ true ≡ b
∧-true true = refl
∧-true false = refl

-- A maximum fits exactly when both of its parts do.
⊔-fits : ∀ m n d → (m ⊔ n ≤ᵇ d) ≡ (m ≤ᵇ d) ∧ (n ≤ᵇ d)
⊔-fits zero n d = refl
⊔-fits (suc m) zero zero = refl
⊔-fits (suc m) zero (suc d) rewrite ∧-true (m ≤ᵇ d) = refl
⊔-fits (suc m) (suc n) zero = refl
⊔-fits (suc m) (suc n) (suc d) = ⊔-fits m n d

-- Comparing the maximum is comparing every field.
maximum-fits : ∀ ℓs d → (maximum ℓs ≤ᵇ d) ≡ all-fit ℓs d
maximum-fits [] d = refl
maximum-fits (ℓ ∷ ℓs) d rewrite ⊔-fits ℓ (maximum ℓs) d | maximum-fits ℓs d = refl

-- A constructor with a field in Set₁ does not fit in Set, and does in Set₁.
_ : all-fit (1 ∷ 0 ∷ []) 0 ≡ false
_ = refl

_ : all-fit (1 ∷ 0 ∷ []) 1 ≡ true
_ = refl

-- A constructor without fields fits anywhere.
_ : ∀ d → all-fit [] d ≡ true
_ = λ d → refl

-- Levels with variables are compared by the kernel's level normal form; the
-- parameter and index telescopes are covered by the executable cases.

data Vec (A : Set) : ℕ → Set where
  nil : Vec A 0
  cons : ∀ {n} → A → Vec A n → Vec A (suc n)

private
  variable
    k : ℕ

-- The element type is a parameter, and the length is a hidden index.
data Witness (A : Set) : Vec A k → Set where
  empty : Witness A nil
  step : ∀ {x} {xs : Vec A k} → Witness A xs → Witness A (cons x xs)

witness : Witness ℕ {k = 1} (cons 0 nil)
witness = step empty

witness-length : ∀ {A : Set} {xs : Vec A k} → Witness A xs → ℕ
witness-length empty = 0
witness-length (step rest) = suc (witness-length rest)

length-one : witness-length witness ≡ 1
length-one = refl

-- The same generalized index can constrain a constructor field and result.
private
  variable
    n : ℕ

data Bounded : ℕ → Set where
  first : Bounded (suc n)
  next : Bounded n → Bounded (suc n)

value : Bounded n → ℕ
value first = zero
value (next i) = suc (value i)

count-steps : value (next (next (first {n = zero}))) ≡ 2
count-steps = refl

-- The constructor determines the shared type of x and y. The dependent
-- index of IsEquality then fixes the type of its untyped evidence field.
module _ {A : Set} (equal : A → A → Set) where
  data Related (x y : _) : Set where
    proof : equal x y → Related x y

  start : ∀ {x y} → Related x y → equal x y
  start (proof value) = value

  start-proof : ∀ {x y} (p : equal x y) → start (proof p) ≡ p
  start-proof p = refl

  data IsEquality {x y} : Related x y → Set where
    exact : ∀ evidence → IsEquality (proof evidence)

  recover : {x y : A} {r : Related x y} → IsEquality r → equal x y
  recover (exact evidence) = evidence

-- The last constructor fixes the universe of A in the index and in
-- the first constructor. Both cases return the same index.
module InferredUniverse where
  open import Agda.Primitive using (Level) renaming (_⊔_ to _⊔ˡ_)

  module _ {a p : Level} where
    data AtLevel (A : Set a) : Set where
      here : AtLevel A

    data AtIndex {A} (P : A → Set p) : A → Set (a ⊔ˡ p) where
      direct : (x : A) → P x → AtIndex P x
      tagged : (x : A) → AtLevel A → AtIndex P x

    index : {A : Set a} {P : A → Set p} {x : A} → AtIndex P x → A
    index (direct x _) = x
    index (tagged x _) = x

    index-law : {A : Set a} {P : A → Set p} {x : A} (w : AtIndex P x) →
                index w ≡ x
    index-law (direct _ _) = refl
    index-law (tagged _ _) = refl

------------------------------------------------------------------------
-- A homogeneous square between two previously checked paths. A is the
-- target family at one fixed parameter spine. Both the edges and the
-- proposed common endpoints may have been computed in a field context.
module SquareEdges where
  data End : Set where
    lo hi : End

  data I : Set where
    end : End → I
    neutral : ℕ → I

  choose : ∀ {A : Set} → A → A → End → A
  choose x y lo = x
  choose x y hi = y

  record Edge (A : Set) : Set where
    constructor edge
    field
      point : End → A
      run : I → A
      computes : ∀ j → run (end j) ≡ point j

  open Edge using (point; run; computes)

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl eq = eq

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  module Square {A : Set} (edges : End → Edge A) (shared : End → A)
                (inside : ℕ → ℕ → A) where
    -- Compare both declared endpoints of both edges to the shared ones.
    Checked : Set
    Checked = ∀ i j → point (edges i) j ≡ shared j

    -- Either coordinate can reach an endpoint first.
    outer-first inner-first : I → I → A
    outer-first (end i) j = run (edges i) j
    outer-first (neutral i) (end j) = shared j
    outer-first (neutral i) (neutral j) = inside i j

    inner-first i (end j) = shared j
    inner-first (end i) (neutral j) = run (edges i) (neutral j)
    inner-first (neutral i) (neutral j) = inside i j

    Agree : Set
    Agree = ∀ i j → outer-first i j ≡ inner-first i j

    sufficient : Checked → Agree
    sufficient ok (end i) (end j) = trans (computes (edges i) j) (ok i j)
    sufficient ok (end i) (neutral j) = refl
    sufficient ok (neutral i) (end j) = refl
    sufficient ok (neutral i) (neutral j) = refl

    necessary : Agree → Checked
    necessary agree i j = trans (sym (computes (edges i) j)) (agree (end i) (end j))

  -- Pointwise congruence computes its endpoints even when the original
  -- path is an arbitrary field of the constructor.
  image : ∀ {A B : Set} → (A → B) → Edge A → Edge B
  image f p = edge (λ j → f (point p j)) (λ j → f (run p j)) law
    where
      law : ∀ j → f (run p (end j)) ≡ f (point p j)
      law j rewrite computes p j = refl

  module Delta {A H : Set} (η : A → H) (p : Edge A) (ε : Edge H)
               (earlier : ∀ j → point ε j ≡ η (point p j))
               (inside : ℕ → ℕ → H) where
    common : End → H
    common j = η (point p j)

    module δ = Square (choose ε (image η p)) common inside

    checked : δ.Checked
    checked lo j = earlier j
    checked hi j = refl

    agrees : δ.Agree
    agrees = δ.sufficient checked

    -- TestDelta's computation at i1 still holds when j is neutral.
    right : ∀ j → δ.inner-first (end hi) j ≡ η (run p j)
    right j = sym (agrees (end hi) j)

    -- The same argument permits two copies of an earlier edge.
    module Repeat = Square (choose ε ε) common inside

    repeated : Repeat.Agree
    repeated = Repeat.sufficient (λ { lo j → earlier j ; hi j → earlier j })

    -- Reversing the congruence edge can only work when the two images
    -- agree. The behavior of interval negation away from the endpoints
    -- is immaterial to this obstruction.
    module Reversal (neg : I → I) (neg0 : neg (end lo) ≡ end hi)
                    (neg1 : neg (end hi) ≡ end lo) where
      reverse : Edge A
      reverse = edge (choose (point p hi) (point p lo)) (λ j → run p (neg j)) law
        where
          law : ∀ j → run p (neg (end j)) ≡ choose (point p hi) (point p lo) j
          law lo rewrite neg0 = computes p hi
          law hi rewrite neg1 = computes p lo

      module Wrong = Square (choose ε (image η reverse)) common inside

      forces-equality : Wrong.Agree → common lo ≡ common hi
      forces-equality agree = sym (Wrong.necessary agree hi lo)

      coincident : common lo ≡ common hi → Wrong.Agree
      coincident eq = Wrong.sufficient consistent
        where
          consistent : Wrong.Checked
          consistent lo j = earlier j
          consistent hi lo = sym eq
          consistent hi hi = eq

  -- The edges may differ at an open position. Reversing one of them
  -- here forces a contradiction at the corner (hi , lo).
  module Example where
    line : ℕ → Edge ℕ
    line n = edge (choose 0 1) apply (λ _ → refl)
      where
        apply : I → ℕ
        apply (end j) = choose 0 1 j
        apply (neutral _) = n

    module Good = Delta (λ x → x) (line 2) (line 3) (λ _ → refl) (λ _ _ → 4)

    left : Good.δ.outer-first (end lo) (neutral 0) ≡ 3
    left = refl

    right : Good.δ.inner-first (end hi) (neutral 0) ≡ 2
    right = Good.right (neutral 0)

    flip : I → I
    flip (end lo) = end hi
    flip (end hi) = end lo
    flip (neutral i) = neutral i

    module Bad = Good.Reversal flip refl refl

    data Empty : Set where

    impossible : 0 ≡ 1 → Empty
    impossible ()

    disagreement : Bad.Wrong.Agree → Empty
    disagreement agree = impossible (Bad.forces-equality agree)

  -- In a successor-indexed family the image of an earlier line and
  -- the two outer edges all land in the same twice-raised fibre.
  module Raised (A : ℕ → Set) (n : ℕ) (wrap : A (suc n) → A (suc (suc n)))
                (p : Edge (A (suc n))) (fixed : A (suc (suc n)))
                (edges : End → Edge (A (suc (suc n))))
                (inside : ℕ → ℕ → A (suc (suc n))) where
    B : Set
    B = A (suc (suc n))

    Checked : Set
    Checked = ∀ i j → point (edges i) j ≡ choose (wrap (point p i)) fixed j

    side : I → End → B
    side i lo = wrap (run p i)
    side i hi = fixed

    corners : Checked → ∀ i j → run (edges i) (end j) ≡ side (end i) j
    corners ok i lo = trans (computes (edges i) lo)
                            (trans (ok i lo) (sym (computes (image wrap p) i)))
    corners ok i hi = trans (computes (edges i) hi) (ok i hi)

    reduce : I → I → B
    reduce (end i) j = run (edges i) j
    reduce (neutral i) (end j) = side (neutral i) j
    reduce (neutral i) (neutral j) = inside i j

    -- The equation at a generic coordinate is stronger than agreement
    -- at the corners. Replacing the image by an endpoint would force
    -- the image of the entire line to be constant.
    inner-face : Checked → ∀ i j → reduce i (end j) ≡ side i j
    inner-face ok (end i) j = corners ok i j
    inner-face ok (neutral i) j = refl

    frozen : Checked → (∀ i → reduce i (end lo) ≡ wrap (point p lo)) →
             ∀ i → wrap (run p i) ≡ wrap (point p lo)
    frozen ok eq i = trans (sym (inner-face ok i lo)) (eq i)

  module MovingExample where
    constant : Edge ℕ
    constant = edge (λ _ → 1) (λ _ → 1) (λ _ → refl)

    module R = Raised (λ _ → ℕ) 0 (λ x → x) (Example.line 2) 1
                      (choose (Example.line 3) constant) (λ _ _ → 4)

    checked : R.Checked
    checked lo lo = refl
    checked lo hi = refl
    checked hi lo = refl
    checked hi hi = refl

    open-face : R.reduce (neutral 0) (end lo) ≡ 2
    open-face = R.inner-face checked (neutral 0) lo

    impossible : 2 ≡ 0 → Example.Empty
    impossible ()

    cannot-freeze : (∀ i → R.reduce i (end lo) ≡ 0) → Example.Empty
    cannot-freeze eq = impossible (R.frozen checked eq (neutral 0))

  -- The relation in the carrier is fixed before choosing the vertices.
  -- A witness of R b c supplies the moving side, while composition
  -- supplies the outer edge ending at c.
  module RelationSquare {A B : Set} (R : A → A → Set)
                        (vertex : A → B)
                        (line : ∀ {x y} → R x y → Edge B)
                        (ends : ∀ {x y} (r : R x y) j →
                                point (line r) j ≡ choose (vertex x) (vertex y) j)
                        (compose : ∀ {x y z} → R x y → R y z → R x z)
                        {a b c : A} (r : R a b) (s : R b c)
                        (inside : ℕ → ℕ → B) where
    outer : End → Edge B
    outer lo = line r
    outer hi = line (compose r s)

    side : I → End → B
    side i lo = vertex a
    side i hi = run (line s) i

    at-end : ∀ {x y} (p : R x y) j →
             run (line p) (end j) ≡ choose (vertex x) (vertex y) j
    at-end p j = trans (computes (line p) j) (ends p j)

    corners : ∀ i j → run (outer i) (end j) ≡ side (end i) j
    corners lo lo = at-end r lo
    corners lo hi = trans (at-end r hi) (sym (at-end s lo))
    corners hi lo = at-end (compose r s) lo
    corners hi hi = trans (at-end (compose r s) hi) (sym (at-end s hi))

    fill : I → I → B
    fill (end i) j = run (outer i) j
    fill (neutral i) (end j) = side (neutral i) j
    fill (neutral i) (neutral j) = inside i j

    moving : ∀ i → fill i (end hi) ≡ run (line s) i
    moving (end i) = corners i hi
    moving (neutral i) = refl

-- The later alias determines the universe of a constructor field.
module MutualField where
  mutual
    data Wrapped : Set where
      wrap : Inner → Wrapped
    Inner = List ℕ

  unwrap : Wrapped → List ℕ
  unwrap (wrap xs) = xs

  unwrap-β : unwrap (wrap (zero ∷ [])) ≡ (zero ∷ [])
  unwrap-β = refl
