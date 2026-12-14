module topology where

open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Point-set topology with subsets as predicates. Everything here is
-- constructive; where classical topology would use excluded middle, the
-- comments say what is proved instead.

------------------------------------------------------------------------
-- Logic

data ⊥ : Set where

¬_ : ∀ {ℓ : Level} → Set ℓ → Set ℓ
¬ A = A → ⊥

infixr 2 _×_
infix  1 _↔_

record _×_ {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor _,ˣ_
  field
    first  : A
    second : B

open _×_ using (first; second)

record _↔_ (A B : Set) : Set where
  constructor equivalence
  field
    to   : A → B
    from : B → A

open _↔_ using (to; from)

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

-- Openness is a property of predicates, which live in Set₁; small facts
-- are lifted to that level.
record Lift (A : Set) : Set₁ where
  constructor lift
  field
    lower : A

------------------------------------------------------------------------
-- Spaces

-- A subset of X is a predicate on X.
Subset : Set → Set₁
Subset X = X → Set

_∩_ : ∀ {X} → Subset X → Subset X → Subset X
(U ∩ V) x = U x × V x

-- A topology picks out the open subsets. It contains the whole space and
-- the empty set, and it is closed under binary intersections and under
-- unions of arbitrary families. Openness depends only on which points a
-- predicate holds of.
record Space : Set₂ where
  field
    Point    : Set
    Open     : Subset Point → Set₁
    whole    : Open (λ _ → ⊤)
    empty    : Open (λ _ → ⊥)
    meet     : ∀ {U V} → Open U → Open V → Open (U ∩ V)
    union    : ∀ {I : Set} (U : I → Subset Point) →
               (∀ i → Open (U i)) → Open (λ x → Σ I (λ i → U i x))
    respects : ∀ {U V} → (∀ x → U x ↔ V x) → Open U → Open V

open Space using (Point; Open)

-- Derived operations every space supports.
module Opens (X : Space) where
  open Space X using (whole; empty; meet; union; respects)

  -- A binary union is the union of a family indexed by the Booleans.
  join : ∀ {U V} → Open X U → Open X V → Open X (λ x → U x ⊎ V x)
  join {U} {V} oU oV =
    respects (λ x → equivalence to′ from′) (union pick (λ { true → oU ; false → oV }))
    where
    pick : Bool → Subset (Point X)
    pick true  = U
    pick false = V
    to′ : ∀ {x} → Σ Bool (λ b → pick b x) → U x ⊎ V x
    to′ (true  , u) = inl u
    to′ (false , v) = inr v
    from′ : ∀ {x} → U x ⊎ V x → Σ Bool (λ b → pick b x)
    from′ (inl u) = true , u
    from′ (inr v) = false , v

  -- A predicate that does not depend on the point is open: it is the
  -- union of copies of the whole space, one for each proof.
  constant : (P : Set) → Open X (λ _ → P)
  constant P = respects (λ x → equivalence fst (λ p → p , tt))
                        (union (λ (_ : P) _ → ⊤) (λ _ → whole))

  -- Restricting an open set by a constant condition keeps it open.
  guarded : (P : Set) {U : Subset (Point X)} → Open X U → Open X (λ x → P × U x)
  guarded P oU = meet (constant P) oU

------------------------------------------------------------------------
-- Continuous maps

-- A map is continuous when the preimage of every open set is open.
Continuous : (X Y : Space) → (Point X → Point Y) → Set₁
Continuous X Y f = ∀ U → Open Y U → Open X (λ x → U (f x))

id-continuous : ∀ X → Continuous X X (λ x → x)
id-continuous X U oU = oU

∘-continuous : ∀ X Y Z (f : Point X → Point Y) (g : Point Y → Point Z) →
               Continuous X Y f → Continuous Y Z g → Continuous X Z (λ x → g (f x))
∘-continuous X Y Z f g cf cg U oU = cf (λ y → U (g y)) (cg U oU)

-- Constant maps are continuous, in every space.
const-continuous : ∀ X Y (c : Point Y) → Continuous X Y (λ _ → c)
const-continuous X Y c U _ = Opens.constant X (U c)

------------------------------------------------------------------------
-- Closed sets

-- A closed set is the complement of an open set.
Closed : (X : Space) → Subset (Point X) → Set₁
Closed X C = Σ (Subset (Point X)) (λ U → Open X U × (∀ x → C x ↔ ¬ U x))

module ClosedSets (X : Space) where
  open Space X using (whole; empty; union)

  closed-whole : Closed X (λ _ → ⊤)
  closed-whole = (λ _ → ⊥) , (empty ,ˣ λ x → equivalence (λ _ ()) (λ _ → tt))

  closed-empty : Closed X (λ _ → ⊥)
  closed-empty = (λ _ → ⊤) , (whole ,ˣ λ x → equivalence (λ ()) (λ ¬t → ¬t tt))

  -- An intersection of any family of closed sets is closed: its
  -- complement is the union of the complements. (That a finite union of
  -- closed sets is closed needs excluded middle and is not proved.)
  intersection : ∀ {I : Set} (C : I → Subset (Point X)) → (∀ i → Closed X (C i)) →
                 Closed X (λ x → ∀ i → C i x)
  intersection C closed =
    (λ x → Σ _ (λ i → fst (closed i) x)) ,
    (union (λ i → fst (closed i)) (λ i → first (snd (closed i))) ,ˣ λ x →
      equivalence
        (λ all → λ { (i , u) → to (second (snd (closed i)) x) (all i) u })
        (λ none i → from (second (snd (closed i)) x) (λ u → none (i , u))))

-- Preimages of closed sets under continuous maps are closed.
preimage-closed : ∀ X Y (f : Point X → Point Y) → Continuous X Y f →
                  ∀ C → Closed Y C → Closed X (λ x → C (f x))
preimage-closed X Y f cf C (U , (oU ,ˣ c↔)) =
  (λ x → U (f x)) , (cf U oU ,ˣ λ x → c↔ (f x))

------------------------------------------------------------------------
-- The discrete and the indiscrete topologies

-- Every subset is open: every map out of a discrete space is continuous.
Discrete : Set → Space
Discrete A = record
  { Point = A ; Open = λ _ → Lift ⊤
  ; whole = lift tt ; empty = lift tt ; meet = λ _ _ → lift tt
  ; union = λ _ _ → lift tt ; respects = λ _ _ → lift tt }

from-discrete : ∀ A Y (f : A → Point Y) → Continuous (Discrete A) Y f
from-discrete A Y f U _ = lift tt

-- Only the subsets that hold everywhere or nowhere are open: if one point
-- is in U, every point is. Every map into an indiscrete space is
-- continuous.
Indiscrete : Set → Space
Indiscrete A = record
  { Point = A ; Open = λ U → Lift (∀ x y → U x → U y)
  ; whole = lift λ _ _ _ → tt
  ; empty = lift λ _ _ ()
  ; meet = λ { (lift u) (lift v) → lift λ x y p → u x y (first p) ,ˣ v x y (second p) }
  ; union = λ U opens → lift λ { x y (i , p) → i , Lift.lower (opens i) x y p }
  ; respects = λ { e (lift u) → lift λ x y p → to (e y) (u x y (from (e x) p)) } }

to-indiscrete : ∀ X A (f : Point X → A) → Continuous X (Indiscrete A) f
to-indiscrete X A f U (lift u) =
  Space.respects X (λ x → equivalence (λ { (a , p) → u a (f x) p }) (λ q → f x , q))
    (Opens.constant X (Σ A U))

------------------------------------------------------------------------
-- Subspaces

-- The points of X that satisfy S. A subset is open when it is the trace
-- of an open subset of X.
Subspace : (X : Space) → Subset (Point X) → Space
Subspace X S = record
  { Point = Σ (Point X) S
  ; Open = λ V → Σ (Subset (Point X)) (λ U → Open X U × (∀ p → V p ↔ U (fst p)))
  ; whole = (λ _ → ⊤) , (Space.whole X ,ˣ λ p → equivalence (λ _ → tt) (λ _ → tt))
  ; empty = (λ _ → ⊥) , (Space.empty X ,ˣ λ p → equivalence (λ ()) (λ ()))
  ; meet = λ { (U , (oU ,ˣ eU)) (U′ , (oU′ ,ˣ eU′)) →
      (U ∩ U′) , (Space.meet X oU oU′ ,ˣ λ p →
        equivalence (λ q → to (eU p) (first q) ,ˣ to (eU′ p) (second q))
                    (λ q → from (eU p) (first q) ,ˣ from (eU′ p) (second q))) }
  ; union = λ V opens →
      (λ x → Σ _ (λ i → fst (opens i) x)) ,
      (Space.union X (λ i → fst (opens i)) (λ i → first (snd (opens i))) ,ˣ λ p →
        equivalence (λ { (i , v) → i , to (second (snd (opens i)) p) v })
                    (λ { (i , u) → i , from (second (snd (opens i)) p) u }))
  ; respects = λ { e (U , (oU ,ˣ eU)) →
      U , (oU ,ˣ λ p → equivalence (λ v → to (eU p) (from (e p) v))
                                   (λ u → to (e p) (from (eU p) u))) } }

-- The inclusion is continuous, and a map into the subspace is continuous
-- exactly when its composite with the inclusion is.
module SubspaceMaps (X : Space) (S : Subset (Point X)) where
  ι : Point (Subspace X S) → Point X
  ι = fst

  ι-continuous : Continuous (Subspace X S) X ι
  ι-continuous U oU = U , (oU ,ˣ λ p → equivalence (λ u → u) (λ u → u))

  into : ∀ Z (f : Point Z → Point (Subspace X S)) →
         Continuous Z X (λ z → ι (f z)) → Continuous Z (Subspace X S) f
  into Z f cf V (U , (oU ,ˣ e)) =
    Space.respects Z (λ z → equivalence (from (e (f z))) (to (e (f z)))) (cf U oU)

------------------------------------------------------------------------
-- Products

-- A subset of X × Y is open when around each of its points it contains a
-- box U × V of opens.
record Box (X Y : Space) (W : Subset (Point X × Point Y)) (p : Point X × Point Y) : Set₁ where
  field
    U    : Subset (Point X)
    V    : Subset (Point Y)
    oU   : Open X U
    oV   : Open Y V
    inU  : U (first p)
    inV  : V (second p)
    sub  : ∀ q → U (first q) → V (second q) → W q

Product : Space → Space → Space
Product X Y = record
  { Point = Point X × Point Y
  ; Open = λ W → ∀ p → W p → Box X Y W p
  ; whole = λ p _ → record { U = λ _ → ⊤ ; V = λ _ → ⊤ ; oU = Space.whole X ; oV = Space.whole Y
                          ; inU = tt ; inV = tt ; sub = λ _ _ _ → tt }
  ; empty = λ p ()
  ; meet = λ oW oW′ p w → let b = oW p (first w) ; b′ = oW′ p (second w) in record
      { U = Box.U b ∩ Box.U b′ ; V = Box.V b ∩ Box.V b′
      ; oU = Space.meet X (Box.oU b) (Box.oU b′) ; oV = Space.meet Y (Box.oV b) (Box.oV b′)
      ; inU = Box.inU b ,ˣ Box.inU b′ ; inV = Box.inV b ,ˣ Box.inV b′
      ; sub = λ q u v → Box.sub b q (first u) (first v) ,ˣ Box.sub b′ q (second u) (second v) }
  ; union = λ W opens → λ { p (i , w) → let b = opens i p w in record
      { U = Box.U b ; V = Box.V b ; oU = Box.oU b ; oV = Box.oV b
      ; inU = Box.inU b ; inV = Box.inV b ; sub = λ q u v → i , Box.sub b q u v } }
  ; respects = λ e oW p w → let b = oW p (from (e p) w) in record
      { U = Box.U b ; V = Box.V b ; oU = Box.oU b ; oV = Box.oV b
      ; inU = Box.inU b ; inV = Box.inV b ; sub = λ q u v → to (e q) (Box.sub b q u v) } }

module ProductMaps (X Y : Space) where
  π₁-continuous : Continuous (Product X Y) X first
  π₁-continuous U oU p u = record
    { U = U ; V = λ _ → ⊤ ; oU = oU ; oV = Space.whole Y
    ; inU = u ; inV = tt ; sub = λ q u′ _ → u′ }

  π₂-continuous : Continuous (Product X Y) Y second
  π₂-continuous V oV p v = record
    { U = λ _ → ⊤ ; V = V ; oU = Space.whole X ; oV = oV
    ; inU = tt ; inV = v ; sub = λ q _ v′ → v′ }

  -- A map into the product is continuous when both components are: the
  -- preimage of W is the union, over its points, of the preimages of the
  -- boxes around their images.
  pair-continuous : ∀ Z (f : Point Z → Point X) (g : Point Z → Point Y) →
                    Continuous Z X f → Continuous Z Y g →
                    Continuous Z (Product X Y) (λ z → f z ,ˣ g z)
  pair-continuous Z f g cf cg W oW =
    Space.respects Z (λ z → equivalence inside (λ w → (z , w) , around z w)) unionOfBoxes
    where
    box : ∀ z → W (f z ,ˣ g z) → Box X Y W (f z ,ˣ g z)
    box z w = oW (f z ,ˣ g z) w
    around : ∀ z (w : W (f z ,ˣ g z)) → Box.U (box z w) (f z) × Box.V (box z w) (g z)
    around z w = Box.inU (box z w) ,ˣ Box.inV (box z w)
    piece : Σ (Point Z) (λ z → W (f z ,ˣ g z)) → Subset (Point Z)
    piece (z , w) z′ = Box.U (box z w) (f z′) × Box.V (box z w) (g z′)
    unionOfBoxes : Open Z (λ z′ → Σ _ (λ i → piece i z′))
    unionOfBoxes = Space.union Z piece (λ { (z , w) →
      Space.meet Z (cf (Box.U (box z w)) (Box.oU (box z w)))
                   (cg (Box.V (box z w)) (Box.oV (box z w))) })
    inside : ∀ {z′} → Σ _ (λ i → piece i z′) → W (f z′ ,ˣ g z′)
    inside {z′} ((z , w) , (u ,ˣ v)) = Box.sub (box z w) (f z′ ,ˣ g z′) u v

------------------------------------------------------------------------
-- The Sierpiński space

-- Two points, false below true. A subset is open when it is upward
-- closed: if it contains false, it contains true.
Sierpiński : Space
Sierpiński = record
  { Point = Bool ; Open = λ U → Lift (U false → U true)
  ; whole = lift λ _ → tt ; empty = lift λ z → z
  ; meet = λ { (lift u) (lift v) → lift λ p → u (first p) ,ˣ v (second p) }
  ; union = λ U opens → lift λ { (i , p) → i , Lift.lower (opens i) p }
  ; respects = λ { e (lift u) → lift λ p → to (e true) (u (from (e false) p)) } }

-- Continuous maps into the Sierpiński space classify open sets. A
-- continuous map gives the open preimage of {true}. Conversely, an open
-- set U with a decision procedure χ gives a continuous map, and the two
-- constructions are inverse. (Classically every open set is decidable.)
module Classify (X : Space) where
  open Opens X using (join; constant; guarded)

  open-of : (f : Point X → Bool) → Continuous X Sierpiński f → Open X (λ x → f x ≡ true)
  open-of f cf = cf (λ b → b ≡ true) (lift λ _ → refl)

  map-of : (U : Subset (Point X)) (χ : Point X → Bool) → (∀ x → U x ↔ χ x ≡ true) →
           Open X U → Continuous X Sierpiński χ
  map-of U χ decides oU V (lift up) =
    Space.respects X (λ x → equivalence (back x) (forth x)) (join (constant (V false)) (guarded (V true) oU))
    where
    forth : ∀ x → V (χ x) → V false ⊎ (V true × U x)
    forth x v with χ x | from (decides x)
    ... | true  | inU = inr (v ,ˣ inU refl)
    ... | false | _   = inl v
    back : ∀ x → V false ⊎ (V true × U x) → V (χ x)
    back x (inl v) with χ x
    ... | true  = up v
    ... | false = v
    back x (inr (v ,ˣ u)) with χ x | to (decides x) u
    ... | true | _ = v

  -- The round trips.
  open-of-map : (U : Subset (Point X)) (χ : Point X → Bool) →
                (∀ x → U x ↔ χ x ≡ true) → ∀ x → (χ x ≡ true) ↔ U x
  open-of-map U χ decides x = equivalence (from (decides x)) (to (decides x))

-- Swapping the two points is not continuous: the preimage of the open set
-- {true} is {false}, which is not upward closed.
not : Bool → Bool
not true  = false
not false = true

not-discontinuous : ¬ Continuous Sierpiński Sierpiński not
not-discontinuous continuous with Lift.lower (continuous (λ b → b ≡ true) (lift λ _ → refl)) refl
... | ()

-- A map from the space to itself is continuous exactly when it is monotone.
Monotone : (Bool → Bool) → Set
Monotone f = f false ≡ true → f true ≡ true

continuous→monotone : ∀ f → Continuous Sierpiński Sierpiński f → Monotone f
continuous→monotone f continuous = Lift.lower (continuous (λ b → b ≡ true) (lift λ _ → refl))

monotone→continuous : ∀ f → Monotone f → Continuous Sierpiński Sierpiński f
monotone→continuous f mono U (lift open-U) = lift (move (f false) (f true) mono)
  where
  move : ∀ a b → (a ≡ true → b ≡ true) → U a → U b
  move true  true  _ u = u
  move true  false m u with m refl
  ... | ()
  move false true  _ u = open-U u
  move false false _ u = u
