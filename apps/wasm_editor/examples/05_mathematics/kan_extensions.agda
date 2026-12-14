module kan_extensions where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Left and right Kan extensions along a functor K : 𝒞 → 𝒟 between
-- small categories, of functors 𝒞 → Setoid.
--
-- Morphisms of 𝒞 and 𝒟 are compared by propositional equality.
-- Functors take values in setoids: types with an equivalence ∼, because
-- the elements of a Kan extension are families of functions (for Ran)
-- or classes of a quotient (for Lan), and Agda without postulates has
-- neither function extensionality nor quotient types. So every law of
-- a functor and of a natural transformation below holds up to ∼, and
-- two transformations are equal (≋) when their components agree up to
-- ∼ at every element.
--
-- Proved:
-- * the pointwise right Kan extension, the end
--   (Ran F) d = ∫_c (Hom d (K c) → F c), is a functor and satisfies the
--   universal property of a right Kan extension: existence and
--   uniqueness of the factorisation through its counit;
-- * the pointwise left Kan extension, the coend
--   (Lan F) d = ∫^c Hom (K c) d × F c, as the quotient of the triples
--   (c, g, x) by the equivalence the coend relation generates, is a
--   functor with the universal property of a left Kan extension;
-- * along the functor from a discrete category to the one-object
--   category, Ran is a product and Lan a coproduct, as computed below.

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

record Category : Set₁ where
  infixr 9 _∘_
  field
    Obj       : Set
    Hom       : Obj → Obj → Set
    id        : ∀ {A} → Hom A A
    _∘_       : ∀ {A B C} → Hom B C → Hom A B → Hom A C
    identityˡ : ∀ {A B} (f : Hom A B) → id ∘ f ≡ f
    identityʳ : ∀ {A B} (f : Hom A B) → f ∘ id ≡ f
    assoc     : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D) →
                (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)

-- A functor between categories, with equal morphisms.
record Functor (𝒞 𝒟 : Category) : Set where
  open Category 𝒞 using () renaming (Obj to C₀; Hom to C[_,_]; id to idᶜ; _∘_ to _∘ᶜ_)
  open Category 𝒟 using () renaming (Obj to D₀; Hom to D[_,_]; id to idᵈ; _∘_ to _∘ᵈ_)
  field
    K₀   : C₀ → D₀
    K₁   : ∀ {X Y} → C[ X , Y ] → D[ K₀ X , K₀ Y ]
    K-id : ∀ {X} → K₁ (idᶜ {X}) ≡ idᵈ
    K-∘  : ∀ {X Y Z} (f : C[ X , Y ]) (g : C[ Y , Z ]) → K₁ (g ∘ᶜ f) ≡ K₁ g ∘ᵈ K₁ f

-- A functor into setoids.
record SetoidFunctor (𝒞 : Category) : Set₁ where
  open Category 𝒞 using (Obj; Hom; id; _∘_)
  infix 4 _∼_
  field
    F₀      : Obj → Set
    _∼_     : ∀ {X} → F₀ X → F₀ X → Set
    ∼-refl  : ∀ {X} {x : F₀ X} → x ∼ x
    ∼-sym   : ∀ {X} {x y : F₀ X} → x ∼ y → y ∼ x
    ∼-trans : ∀ {X} {x y z : F₀ X} → x ∼ y → y ∼ z → x ∼ z
    F₁      : ∀ {X Y} → Hom X Y → F₀ X → F₀ Y
    F-resp  : ∀ {X Y} (f : Hom X Y) {x y : F₀ X} → x ∼ y → F₁ f x ∼ F₁ f y
    F-id    : ∀ {X} (x : F₀ X) → F₁ id x ∼ x
    F-∘     : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z) (x : F₀ X) →
              F₁ (g ∘ f) x ∼ F₁ g (F₁ f x)

  ≡→∼ : ∀ {X} {x y : F₀ X} → x ≡ y → x ∼ y
  ≡→∼ refl = ∼-refl

module _ {𝒞 : Category} where
  open Category 𝒞 using (Obj; Hom)
  open SetoidFunctor using (F₀; _∼_; F₁)

  -- A natural transformation: components that respect ∼ and commute
  -- with the actions up to ∼.
  record _⇒_ (F G : SetoidFunctor 𝒞) : Set where
    constructor nat
    field
      η       : ∀ X → F₀ F X → F₀ G X
      resp    : ∀ X {x y} → _∼_ F x y → _∼_ G (η X x) (η X y)
      natural : ∀ {X Y} (f : Hom X Y) (x : F₀ F X) → _∼_ G (η Y (F₁ F f x)) (F₁ G f (η X x))

  infix 4 _≋_
  _≋_ : ∀ {F G} → F ⇒ G → F ⇒ G → Set
  _≋_ {G = G} α β = ∀ X x → _∼_ G (_⇒_.η α X x) (_⇒_.η β X x)

  -- Vertical composition.
  _⊙_ : ∀ {F G H} → G ⇒ H → F ⇒ G → F ⇒ H
  _⊙_ {F} {G} {H} θ α = nat (λ X x → η θ X (η α X x)) (λ X p → resp θ X (resp α X p))
    λ f x → SetoidFunctor.∼-trans H (resp θ _ (natural α f x)) (natural θ f (η α _ x))
    where open _⇒_ using (η; resp; natural)

-- Precomposition with K.
_∘K_ : ∀ {𝒞 𝒟} → SetoidFunctor 𝒟 → Functor 𝒞 𝒟 → SetoidFunctor 𝒞
G ∘K K = record
  { F₀ = λ X → G.F₀ (K.K₀ X) ; _∼_ = G._∼_
  ; ∼-refl = G.∼-refl ; ∼-sym = G.∼-sym ; ∼-trans = G.∼-trans
  ; F₁ = λ f → G.F₁ (K.K₁ f) ; F-resp = λ f → G.F-resp (K.K₁ f)
  ; F-id = λ x → G.∼-trans (G.≡→∼ (cong (λ k → G.F₁ k x) K.K-id)) (G.F-id x)
  ; F-∘ = λ f g x → G.∼-trans (G.≡→∼ (cong (λ k → G.F₁ k x) (K.K-∘ f g))) (G.F-∘ (K.K₁ f) (K.K₁ g) x) }
  where
    module G = SetoidFunctor G
    module K = Functor K

-- Whiskering a transformation of functors on 𝒟 with K.
whisker : ∀ {𝒞 𝒟} (K : Functor 𝒞 𝒟) {G H : SetoidFunctor 𝒟} → G ⇒ H → (G ∘K K) ⇒ (H ∘K K)
whisker K σ = nat (λ X → η σ (Functor.K₀ K X)) (λ X → resp σ (Functor.K₀ K X))
                  (λ f x → natural σ (Functor.K₁ K f) x)
  where open _⇒_ using (η; resp; natural)

-- The universal properties of Kan extensions of F along K.
module Universal {𝒞 𝒟 : Category} (K : Functor 𝒞 𝒟) (F : SetoidFunctor 𝒞) where
  record RightKan : Set₁ where
    field
      R       : SetoidFunctor 𝒟
      ε       : (R ∘K K) ⇒ F
      factor  : ∀ {G} → (G ∘K K) ⇒ F → G ⇒ R
      commute : ∀ {G} (α : (G ∘K K) ⇒ F) → ε ⊙ whisker K {G} {R} (factor α) ≋ α
      unique  : ∀ {G} (α : (G ∘K K) ⇒ F) (σ : G ⇒ R) → ε ⊙ whisker K {G} {R} σ ≋ α → σ ≋ factor α

  record LeftKan : Set₁ where
    field
      L       : SetoidFunctor 𝒟
      η       : F ⇒ (L ∘K K)
      factor  : ∀ {G} → F ⇒ (G ∘K K) → L ⇒ G
      commute : ∀ {G} (α : F ⇒ (G ∘K K)) → whisker K {L} {G} (factor α) ⊙ η ≋ α
      unique  : ∀ {G} (α : F ⇒ (G ∘K K)) (σ : L ⇒ G) → whisker K {L} {G} σ ⊙ η ≋ α → σ ≋ factor α

open Universal using (RightKan; LeftKan)

module Pointwise {𝒞 𝒟 : Category} (K : Functor 𝒞 𝒟) (F : SetoidFunctor 𝒞) where
  module C = Category 𝒞
  module D = Category 𝒟
  open Functor K using (K₀; K₁; K-id; K-∘)
  open SetoidFunctor F using (F₀; F₁; _∼_; ∼-refl; ∼-sym; ∼-trans; ≡→∼)
  open _⇒_ using (η; resp; natural)

  ----------------------------------------------------------------------
  -- The right Kan extension as an end. An element at d is a family of
  -- maps Hom d (K c) → F c, natural in c.

  record RanEl (d : D.Obj) : Set where
    field
      τ         : ∀ c → D.Hom d (K₀ c) → F₀ c
      τ-natural : ∀ {c c'} (h : C.Hom c c') (g : D.Hom d (K₀ c)) →
                  F₁ h (τ c g) ∼ τ c' (K₁ h D.∘ g)

  open RanEl using (τ; τ-natural)

  _≈R_ : ∀ {d} → RanEl d → RanEl d → Set
  ρ ≈R σ = ∀ c g → τ ρ c g ∼ τ σ c g

  ran₁ : ∀ {d d'} → D.Hom d d' → RanEl d → RanEl d'
  ran₁ k ρ = record
    { τ = λ c g → τ ρ c (g D.∘ k)
    ; τ-natural = λ {c} {c'} h g →
        ∼-trans (τ-natural ρ h (g D.∘ k)) (≡→∼ (cong (τ ρ c') (sym (D.assoc k g (K₁ h))))) }

  Ran : SetoidFunctor 𝒟
  Ran = record
    { F₀ = RanEl ; _∼_ = _≈R_
    ; ∼-refl = λ c g → ∼-refl ; ∼-sym = λ p c g → ∼-sym (p c g)
    ; ∼-trans = λ p q c g → ∼-trans (p c g) (q c g)
    ; F₁ = ran₁ ; F-resp = λ k p c g → p c (g D.∘ k)
    ; F-id = λ ρ c g → ≡→∼ (cong (τ ρ c) (D.identityʳ g))
    ; F-∘ = λ f g ρ c h → ≡→∼ (cong (τ ρ c) (sym (D.assoc f g h))) }

  -- The counit evaluates a family at the identity.
  counit : (Ran ∘K K) ⇒ F
  counit = nat (λ c ρ → τ ρ c D.id) (λ c p → p c D.id) λ {c} {c'} f ρ →
    ∼-trans (≡→∼ (cong (τ ρ c') (trans (D.identityˡ (K₁ f)) (sym (D.identityʳ (K₁ f))))))
            (∼-sym (τ-natural ρ f D.id))

  module _ {G : SetoidFunctor 𝒟} (α : (G ∘K K) ⇒ F) where
    private module G = SetoidFunctor G

    -- A transformation into F through K determines a transformation
    -- into Ran: x is sent to the family g ↦ α (G g x).
    ran-factor : G ⇒ Ran
    ran-factor = nat
      (λ d x → record
        { τ = λ c g → η α c (G.F₁ g x)
        ; τ-natural = λ {c} {c'} h g →
            ∼-trans (∼-sym (natural α h (G.F₁ g x)))
                    (resp α c' (G.∼-sym (G.F-∘ g (K₁ h) x))) })
      (λ d p c g → resp α c (G.F-resp g p))
      (λ k x c g → resp α c (G.∼-sym (G.F-∘ k g x)))

    ran-commute : counit ⊙ whisker K {G} {Ran} ran-factor ≋ α
    ran-commute c x = resp α c (G.F-id x)

    -- Any factorisation σ agrees with it: naturality of σ at g, read at
    -- the identity, computes σ x at g from the counit.
    ran-unique : (σ : G ⇒ Ran) → counit ⊙ whisker K {G} {Ran} σ ≋ α → σ ≋ ran-factor
    ran-unique σ p d x c g =
      ∼-trans (≡→∼ (cong (τ (η σ d x) c) (sym (D.identityˡ g))))
      (∼-trans (∼-sym (natural σ g x c D.id)) (p c (G.F₁ g x)))

  ran : RightKan K F
  ran = record
    { R = Ran ; ε = counit
    ; factor = λ {G} α → ran-factor {G} α ; commute = λ {G} α → ran-commute {G} α
    ; unique = λ {G} α → ran-unique {G} α }

  ----------------------------------------------------------------------
  -- The left Kan extension as a coend: triples (c, g : K c → d, x : F c)
  -- identified by the equivalence generated by sliding a morphism of 𝒞
  -- from the arrow to the element.

  record LanEl (d : D.Obj) : Set where
    constructor ⟨_,_,_⟩
    field
      obj : C.Obj
      arr : D.Hom (K₀ obj) d
      elt : F₀ obj

  infix 4 _≈L_

  data _≈L_ {d} : LanEl d → LanEl d → Set where
    same    : ∀ {c g x y} → x ∼ y → ⟨ c , g , x ⟩ ≈L ⟨ c , g , y ⟩
    slide   : ∀ {c c'} (h : C.Hom c c') (g : D.Hom (K₀ c') d) (x : F₀ c) →
              ⟨ c , g D.∘ K₁ h , x ⟩ ≈L ⟨ c' , g , F₁ h x ⟩
    ≈-sym   : ∀ {e e'} → e ≈L e' → e' ≈L e
    ≈-trans : ∀ {e e' e''} → e ≈L e' → e' ≈L e'' → e ≈L e''

  ≈-refl : ∀ {d} {e : LanEl d} → e ≈L e
  ≈-refl {e = ⟨ c , g , x ⟩} = same ∼-refl

  arr-≡ : ∀ {d c} {g g' : D.Hom (K₀ c) d} {x} → g ≡ g' → ⟨ c , g , x ⟩ ≈L ⟨ c , g' , x ⟩
  arr-≡ refl = same ∼-refl

  lan₁ : ∀ {d d'} → D.Hom d d' → LanEl d → LanEl d'
  lan₁ k ⟨ c , g , x ⟩ = ⟨ c , k D.∘ g , x ⟩

  lan-resp : ∀ {d d'} (k : D.Hom d d') {e e'} → e ≈L e' → lan₁ k e ≈L lan₁ k e'
  lan-resp k (same p)      = same p
  lan-resp k (slide h g x) = ≈-trans (arr-≡ (sym (D.assoc (K₁ h) g k))) (slide h (k D.∘ g) x)
  lan-resp k (≈-sym p)     = ≈-sym (lan-resp k p)
  lan-resp k (≈-trans p q) = ≈-trans (lan-resp k p) (lan-resp k q)

  Lan : SetoidFunctor 𝒟
  Lan = record
    { F₀ = LanEl ; _∼_ = _≈L_
    ; ∼-refl = ≈-refl ; ∼-sym = ≈-sym ; ∼-trans = ≈-trans
    ; F₁ = lan₁ ; F-resp = lan-resp
    ; F-id = λ { ⟨ c , g , x ⟩ → arr-≡ (D.identityˡ g) }
    ; F-∘ = λ { f g ⟨ c , h , x ⟩ → arr-≡ (D.assoc h f g) } }

  -- The unit includes F c at the identity of K c.
  unit : F ⇒ (Lan ∘K K)
  unit = nat (λ c x → ⟨ c , D.id , x ⟩) (λ c p → same p) λ f x →
    ≈-trans (≈-sym (slide f D.id x)) (arr-≡ (trans (D.identityˡ (K₁ f)) (sym (D.identityʳ (K₁ f)))))

  module _ {G : SetoidFunctor 𝒟} (α : F ⇒ (G ∘K K)) where
    private module G = SetoidFunctor G

    -- The class of (c, g, x) goes to G g (α x); sliding is respected
    -- because α is natural.
    lan-map : ∀ d → LanEl d → G.F₀ d
    lan-map d ⟨ c , g , x ⟩ = G.F₁ g (η α c x)

    lan-map-resp : ∀ d {e e'} → e ≈L e' → lan-map d e G.∼ lan-map d e'
    lan-map-resp d (same {g = g} p) = G.F-resp g (resp α _ p)
    lan-map-resp d (slide {c} {c'} h g x) =
      G.∼-trans (G.F-∘ (K₁ h) g (η α c x)) (G.F-resp g (G.∼-sym (natural α h x)))
    lan-map-resp d (≈-sym p)     = G.∼-sym (lan-map-resp d p)
    lan-map-resp d (≈-trans p q) = G.∼-trans (lan-map-resp d p) (lan-map-resp d q)

    lan-factor : Lan ⇒ G
    lan-factor = nat lan-map lan-map-resp λ { k ⟨ c , g , x ⟩ → G.F-∘ g k (η α c x) }

    lan-commute : whisker K {Lan} {G} lan-factor ⊙ unit ≋ α
    lan-commute c x = G.F-id (η α c x)

    -- Any factorisation σ agrees with it: (c, g, x) is the image of the
    -- unit's (c, id, x) under g.
    lan-unique : (σ : Lan ⇒ G) → whisker K {Lan} {G} σ ⊙ unit ≋ α → σ ≋ lan-factor
    lan-unique σ p d ⟨ c , g , x ⟩ =
      G.∼-trans (resp σ d (arr-≡ (sym (D.identityʳ g))))
      (G.∼-trans (natural σ g ⟨ c , D.id , x ⟩) (G.F-resp g (p c x)))

  lan : LeftKan K F
  lan = record
    { L = Lan ; η = unit
    ; factor = λ {G} α → lan-factor {G} α ; commute = λ {G} α → lan-commute {G} α
    ; unique = λ {G} α → lan-unique {G} α }

------------------------------------------------------------------------
-- Along the functor from a discrete category to the one-object
-- category, Ran is the product of the values and Lan their coproduct.

Discrete : Set → Category
Discrete A = record
  { Obj = A ; Hom = _≡_ ; id = refl ; _∘_ = λ g f → trans f g
  ; identityˡ = trans-reflʳ ; identityʳ = λ f → refl
  ; assoc = λ { refl g h → refl } }
  where
    trans-reflʳ : ∀ {x y : A} (p : x ≡ y) → trans p refl ≡ p
    trans-reflʳ refl = refl

One : Category
One = record
  { Obj = ⊤ ; Hom = λ _ _ → ⊤ ; id = tt ; _∘_ = λ _ _ → tt
  ; identityˡ = λ _ → refl ; identityʳ = λ _ → refl ; assoc = λ _ _ _ → refl }

! : Functor (Discrete Bool) One
! = record { K₀ = λ _ → tt ; K₁ = λ _ → tt ; K-id = refl ; K-∘ = λ _ _ → refl }

-- A number at true and a truth value at false.
Value : Bool → Set
Value true  = Nat
Value false = Bool

transport : ∀ {a b} → a ≡ b → Value a → Value b
transport refl v = v

F : SetoidFunctor (Discrete Bool)
F = record
  { F₀ = Value ; _∼_ = _≡_ ; ∼-refl = refl ; ∼-sym = sym ; ∼-trans = trans
  ; F₁ = transport ; F-resp = λ f → cong (transport f)
  ; F-id = λ x → refl ; F-∘ = λ { refl refl x → refl } }

open Pointwise ! F using (RanEl; LanEl; ⟨_,_,_⟩; counit; lan-factor)

-- An element of Ran F at the one object is a pair, one value at each
-- point; the counit projects it.
pair : Nat → Bool → RanEl tt
pair n b = record { τ = τ ; τ-natural = λ { refl g → refl } }
  where
    τ : ∀ c → ⊤ → Value c
    τ true  _ = n
    τ false _ = b

first : _⇒_.η counit true (pair 3 false) ≡ 3
first = refl

second : _⇒_.η counit false (pair 3 false) ≡ false
second = refl

-- The constant functor at ℕ, and the transformation from F that keeps
-- numbers and counts a true value as 1. Lan F factors it as a copairing.
Constant : SetoidFunctor One
Constant = record
  { F₀ = λ _ → Nat ; _∼_ = _≡_ ; ∼-refl = refl ; ∼-sym = sym ; ∼-trans = trans
  ; F₁ = λ _ n → n ; F-resp = λ _ p → p ; F-id = λ _ → refl ; F-∘ = λ _ _ _ → refl }

count : F ⇒ (Constant ∘K !)
count = nat value (λ c p → cong (value c) p) λ { refl x → refl }
  where
    value : ∀ c → Value c → Nat
    value true  n     = n
    value false true  = 1
    value false false = 0

copair-left : _⇒_.η (lan-factor {Constant} count) tt ⟨ true , tt , 5 ⟩ ≡ 5
copair-left = refl

copair-right : _⇒_.η (lan-factor {Constant} count) tt ⟨ false , tt , true ⟩ ≡ 1
copair-right = refl
