{-# OPTIONS --safe --without-K #-}

module positivity_walk where

open import Agda.Builtin.Equality using (_≡_; refl)

-- How a datatype occurs in the type of a constructor field: not at all (∅),
-- only strictly positively (⊕), or in some other way (⊖). A definition is
-- accepted when every field is ∅ or ⊕.
data Occurrence : Set where
  ∅ ⊕ ⊖ : Occurrence

-- Occurrences in two parts of a type combine to the worse one.
infixl 6 _∨_

_∨_ : Occurrence → Occurrence → Occurrence
∅ ∨ o = o
⊕ ∨ ∅ = ⊕
⊕ ∨ ⊕ = ⊕
⊕ ∨ ⊖ = ⊖
⊖ ∨ o = ⊖

-- Under an argument position: a strictly positive position keeps the
-- occurrence, any other position turns it into ⊖.
infixl 7 _∙_

_∙_ : (position inner : Occurrence) → Occurrence
p ∙ ∅ = ∅
∅ ∙ ⊕ = ⊖
∅ ∙ ⊖ = ⊖
⊕ ∙ ⊕ = ⊕
⊕ ∙ ⊖ = ⊖
⊖ ∙ ⊕ = ⊖
⊖ ∙ ⊖ = ⊖

∨-identityˡ : ∀ o → ∅ ∨ o ≡ o
∨-identityˡ o = refl

∨-identityʳ : ∀ o → o ∨ ∅ ≡ o
∨-identityʳ ∅ = refl
∨-identityʳ ⊕ = refl
∨-identityʳ ⊖ = refl

∨-idem : ∀ o → o ∨ o ≡ o
∨-idem ∅ = refl
∨-idem ⊕ = refl
∨-idem ⊖ = refl

∨-comm : ∀ a b → a ∨ b ≡ b ∨ a
∨-comm ∅ ∅ = refl
∨-comm ∅ ⊕ = refl
∨-comm ∅ ⊖ = refl
∨-comm ⊕ ∅ = refl
∨-comm ⊕ ⊕ = refl
∨-comm ⊕ ⊖ = refl
∨-comm ⊖ ∅ = refl
∨-comm ⊖ ⊕ = refl
∨-comm ⊖ ⊖ = refl

∨-assoc : ∀ a b c → (a ∨ b) ∨ c ≡ a ∨ (b ∨ c)
∨-assoc ∅ b c = refl
∨-assoc ⊕ ∅ c = refl
∨-assoc ⊕ ⊕ ∅ = refl
∨-assoc ⊕ ⊕ ⊕ = refl
∨-assoc ⊕ ⊕ ⊖ = refl
∨-assoc ⊕ ⊖ c = refl
∨-assoc ⊖ b c = refl

-- One bad occurrence anywhere rejects the whole field.
⊖-absorbs : ∀ o → o ∨ ⊖ ≡ ⊖
⊖-absorbs ∅ = refl
⊖-absorbs ⊕ = refl
⊖-absorbs ⊖ = refl

-- An absent datatype stays absent under any position.
∙-absent : ∀ p → p ∙ ∅ ≡ ∅
∙-absent p = refl

-- Nesting inside a strictly positive parameter, such as List D, is harmless.
∙-positive : ∀ o → ⊕ ∙ o ≡ o
∙-positive ∅ = refl
∙-positive ⊕ = refl
∙-positive ⊖ = refl

-- Under any other position an occurrence is bad: (D → A) → D is rejected.
∙-negative : ∀ p → ⊖ ∙ ⊕ ≡ ⊖ ∨ p ∙ ∅
∙-negative p = refl

-- To the left of an arrow every occurrence is bad.
left-of-arrow : Occurrence → Occurrence
left-of-arrow o = ⊖ ∙ o

left-of-arrow-bad : ∀ o → left-of-arrow o ∨ o ≡ left-of-arrow o ∨ ⊖ ∙ o
left-of-arrow-bad ∅ = refl
left-of-arrow-bad ⊕ = refl
left-of-arrow-bad ⊖ = refl

-- A position that is not strictly positive never yields ⊕.
data ⊥ : Set where

never-positive : ∀ o → ⊖ ∙ o ≡ ⊕ → ⊥
never-positive ∅ ()
never-positive ⊕ ()
never-positive ⊖ ()

-- That strict positivity makes datatypes well-founded is the standard
-- metatheory of inductive types and is assumed, not proved here.

------------------------------------------------------------------------
-- Mutual definitions: a bad occurrence on a cycle

-- In a mutual block, a definition can occur in itself through the others.
-- The original one-pass check looked, for each definition in turn, only at
-- occurrences of that definition and of definitions not yet marked as
-- defined. Once D was defined, an occurrence of D in E was invisible while E
-- was checked, so `D = d : E → D`, `E = e : (D → ⊥) → E` was accepted
-- even though E occurs in itself to the left of an arrow through D.
--
-- The model is an occurrence graph: an edge a → b labelled o says that b
-- occurs in a field of a with occurrence o (⊕ or ⊖, never ∅). A walk from
-- a to c composes its labels with `_∙_`, so its label is how c occurs in a
-- through the walk. It proves that a definition occurs in itself badly
-- (a closed walk labelled ⊖) exactly when some ⊖ edge lies on a cycle,
-- so a checker may decide positivity per strongly connected component:
-- reject exactly the ⊖ edges whose target reaches their source. It also
-- shows that a block with no ⊖ edge among its members has no bad cycle, and
-- that the order-dependent check above misses the example. The model omits
-- parameters (`info.positive`), indices, records, and how edges are read
-- off constructor types; it is not a proof about `positivity.ml`.

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

infixr 4 _,_
infixr 2 _×_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data Present : Occurrence → Set where
  ⊕ : Present ⊕
  ⊖ : Present ⊖

module Mutual
  (Node : Set)
  (Edge : Node → Node → Occurrence → Set)
  (present : ∀ {a b o} → Edge a b o → Present o) where

  data Walk : Node → Node → Occurrence → Set where
    edge : ∀ {a b o} → Edge a b o → Walk a b o
    step : ∀ {a b c p q} → Edge a b p → Walk b c q → Walk a c (p ∙ q)

  -- Reachability, ignoring labels, including the empty walk.
  data Reach : Node → Node → Set where
    here : ∀ {a} → Reach a a
    there : ∀ {a b c o} → Edge a b o → Reach b c → Reach a c

  reach-++ : ∀ {a b c} → Reach a b → Reach b c → Reach a c
  reach-++ here r = r
  reach-++ (there e r) s = there e (reach-++ r s)

  walk-reach : ∀ {a c o} → Walk a c o → Reach a c
  walk-reach (edge e) = there e here
  walk-reach (step e w) = there e (walk-reach w)

  walk-present : ∀ {a c o} → Walk a c o → Present o
  walk-present (edge e) = present e
  walk-present (step e w) with present e | walk-present w
  ... | ⊕ | ⊕ = ⊕
  ... | ⊕ | ⊖ = ⊖
  ... | ⊖ | ⊕ = ⊖
  ... | ⊖ | ⊖ = ⊖

  record BadEdge (a c : Node) : Set where
    constructor bad
    field
      {from to} : Node
      before : Reach a from
      negative : Edge from to ⊖
      after : Reach to c

  -- A walk labelled ⊖ passes through a ⊖ edge.
  walk-bad : ∀ {a c o} → Walk a c o → o ≡ ⊖ → BadEdge a c
  walk-bad (edge e) refl = bad here e here
  walk-bad (step e w) label with present e | walk-present w
  ... | ⊖ | _ = bad here e (walk-reach w)
  ... | ⊕ | ⊖ with walk-bad w refl
  ...   | bad before negative after = bad (there e before) negative after
  walk-bad (step e w) () | ⊕ | ⊕

  -- A ⊖ edge followed by a way back is a closed walk labelled ⊖.
  reach-walk : ∀ {a c} → Reach a c → (a ≡ c) ⊎ Σ Occurrence (λ o → Walk a c o)
  reach-walk here = left refl
  reach-walk (there {o = o} e r) with reach-walk r
  ... | left refl = right (o , edge e)
  ... | right (q , w) = right (_ , step e w)

  ⊖-∙ : ∀ {o} → Present o → ⊖ ∙ o ≡ ⊖
  ⊖-∙ ⊕ = refl
  ⊖-∙ ⊖ = refl

  relabel : ∀ {a c o o′} → Walk a c o → o ≡ o′ → Walk a c o′
  relabel w refl = w

  cycle-walk : ∀ {x y} → Edge x y ⊖ → Reach y x → Walk x x ⊖
  cycle-walk e r with reach-walk r
  ... | left refl = edge e
  ... | right (q , w) = relabel (step e w) (⊖-∙ (walk-present w))

  -- A definition occurs badly in itself exactly when a ⊖ edge lies on a
  -- cycle.
  bad-cycle : ∀ {a} → Walk a a ⊖ → Σ Node (λ x → Σ Node (λ y → Edge x y ⊖ × Reach y x))
  bad-cycle w with walk-bad w refl
  ... | bad {from} {to} before negative after = from , to , negative , reach-++ after before

  cycle-bad : ∀ {x y} → Edge x y ⊖ → Reach y x → Σ Node (λ a → Walk a a ⊖)
  cycle-bad {x} e r = x , cycle-walk e r

  -- A block with no ⊖ edge has no bad cycle.
  all-positive : (∀ {a b} → Edge a b ⊖ → ⊥) → ∀ {a} → Walk a a ⊖ → ⊥
  all-positive none w with bad-cycle w
  ... | _ , _ , negative , _ = none negative

-- The order-dependent check misses the bad cycle of the example.
module Example where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  data Name : Set where
    D E : Name

  -- `d : E → D` and `e : (D → ⊥) → E`.
  data Edge : Name → Name → Occurrence → Set where
    d-field : Edge D E ⊕
    e-field : Edge E D ⊖

  present : ∀ {a b o} → Edge a b o → Present o
  present d-field = ⊕
  present e-field = ⊖

  open Mutual Name Edge present using (Walk; step; edge)

  e-in-e : Walk E E ⊖
  e-in-e = step e-field (edge d-field)

  -- The checker's view: the occurrences in a definition's fields.
  fields : Name → List (Σ Name (λ _ → Occurrence))
  fields D = (E , ⊕) ∷ []
  fields E = (D , ⊖) ∷ []

  same : Name → Name → Bool
  same D D = true
  same E E = true
  same _ _ = false

  member : Name → List Name → Bool
  member a [] = false
  member a (b ∷ bs) with same a b
  ... | true = true
  ... | false = member a bs

  -- An occurrence is examined when it names the definition being checked
  -- or one not yet defined; `⊖` among the examined ones rejects.
  examined-bad : Name → List Name → List (Σ Name (λ _ → Occurrence)) → Bool
  examined-bad self defined [] = false
  examined-bad self defined ((b , ⊖) ∷ rest) with same b self | member b defined
  ... | true | _ = true
  ... | false | false = true
  ... | false | true = examined-bad self defined rest
  examined-bad self defined ((b , _) ∷ rest) = examined-bad self defined rest

  -- Check the definitions in order, marking each defined after its check.
  in-order : List Name → List Name → Bool
  in-order defined [] = true
  in-order defined (a ∷ rest) with examined-bad a defined (fields a)
  ... | true = false
  ... | false = in-order (a ∷ defined) rest

  -- Checking D first accepts the block, although E occurs badly in E.
  missed : in-order [] (D ∷ E ∷ []) ≡ true
  missed = refl

  -- Checking E first rejects it: the verdict depends on the order.
  caught : in-order [] (E ∷ D ∷ []) ≡ false
  caught = refl
