module category_theory where

open import Agda.Primitive using (Level; lsuc; lzero; _⊔_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality

cong : ∀ {a b : Level} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
        x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {a : Level} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {a : Level} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Categories

-- Objects, morphisms, an equivalence of parallel morphisms, identities and
-- composition, with the unit and associativity laws. Composition respects
-- the equivalence.
record Category (o h : Level) : Set (lsuc (o ⊔ h)) where
  infixr 9 _∘_
  infix  4 _≈_
  field
    Obj       : Set o
    _⇒_       : Obj → Obj → Set h
    _≈_       : ∀ {A B} → A ⇒ B → A ⇒ B → Set h
    id        : ∀ {A} → A ⇒ A
    _∘_       : ∀ {A B C} → B ⇒ C → A ⇒ B → A ⇒ C
    ≈-refl    : ∀ {A B} {f : A ⇒ B} → f ≈ f
    ≈-sym     : ∀ {A B} {f g : A ⇒ B} → f ≈ g → g ≈ f
    ≈-trans   : ∀ {A B} {f g k : A ⇒ B} → f ≈ g → g ≈ k → f ≈ k
    ∘-resp    : ∀ {A B C} {f g : B ⇒ C} {k l : A ⇒ B} → f ≈ g → k ≈ l → f ∘ k ≈ g ∘ l
    identityˡ : ∀ {A B} {f : A ⇒ B} → id ∘ f ≈ f
    identityʳ : ∀ {A B} {f : A ⇒ B} → f ∘ id ≈ f
    assoc     : ∀ {A B C D} {f : A ⇒ B} {g : B ⇒ C} {k : C ⇒ D} →
                (k ∘ g) ∘ f ≈ k ∘ (g ∘ f)

------------------------------------------------------------------------
-- Theorems that hold in every category

module Theory {o h : Level} (𝒞 : Category o h) where
  open Category 𝒞 using (Obj; _⇒_; _≈_; id; _∘_; ≈-refl; ≈-sym; ≈-trans; ∘-resp;
                         identityˡ; identityʳ; assoc)

  infixr 2 _≈⟨_⟩_
  infix  3 _∎

  _≈⟨_⟩_ : ∀ {A B} (f : A ⇒ B) {g k : A ⇒ B} → f ≈ g → g ≈ k → f ≈ k
  f ≈⟨ p ⟩ q = ≈-trans p q

  _∎ : ∀ {A B} (f : A ⇒ B) → f ≈ f
  f ∎ = ≈-refl

  -- Identity morphisms are unique.
  id-unique : ∀ {A} (e : A ⇒ A) → (∀ {B} (f : A ⇒ B) → f ∘ e ≈ f) → e ≈ id
  id-unique e right = ≈-trans (≈-sym identityˡ) (right id)

  -- A morphism has at most one inverse: g ≈ g ∘ (f ∘ k) ≈ (g ∘ f) ∘ k ≈ k.
  inverse-unique : ∀ {A B} {f : A ⇒ B} {g k : B ⇒ A} → g ∘ f ≈ id → f ∘ k ≈ id → g ≈ k
  inverse-unique {f = f} {g} {k} left right =
    g                ≈⟨ ≈-sym identityʳ ⟩
    g ∘ id           ≈⟨ ∘-resp ≈-refl (≈-sym right) ⟩
    g ∘ (f ∘ k)      ≈⟨ ≈-sym assoc ⟩
    (g ∘ f) ∘ k      ≈⟨ ∘-resp left ≈-refl ⟩
    id ∘ k           ≈⟨ identityˡ ⟩
    k                ∎

  -- Isomorphisms, and the fact that they compose.
  record _≅_ (A B : Obj) : Set h where
    field
      to     : A ⇒ B
      from   : B ⇒ A
      from∘to : from ∘ to ≈ id
      to∘from : to ∘ from ≈ id

  ≅-refl : ∀ {A} → A ≅ A
  ≅-refl = record { to = id ; from = id ; from∘to = identityˡ ; to∘from = identityˡ }

  ≅-sym : ∀ {A B} → A ≅ B → B ≅ A
  ≅-sym i = record { to = _≅_.from i ; from = _≅_.to i
                   ; from∘to = _≅_.to∘from i ; to∘from = _≅_.from∘to i }

  ≅-trans : ∀ {A B C} → A ≅ B → B ≅ C → A ≅ C
  ≅-trans {A} {B} {C} i j = record
    { to = _≅_.to j ∘ _≅_.to i ; from = _≅_.from i ∘ _≅_.from j
    ; from∘to = cancel (_≅_.from∘to j) (_≅_.from∘to i)
    ; to∘from = cancel (_≅_.to∘from i) (_≅_.to∘from j) }
    where
    cancel : ∀ {X Y Z} {a : X ⇒ Y} {b : Y ⇒ Z} {c : Z ⇒ Y} {d : Y ⇒ X} →
             c ∘ b ≈ id → d ∘ a ≈ id → (d ∘ c) ∘ (b ∘ a) ≈ id
    cancel {a = a} {b} {c} {d} cb da =
      (d ∘ c) ∘ (b ∘ a)    ≈⟨ assoc ⟩
      d ∘ (c ∘ (b ∘ a))    ≈⟨ ∘-resp ≈-refl (≈-sym assoc) ⟩
      d ∘ ((c ∘ b) ∘ a)    ≈⟨ ∘-resp ≈-refl (∘-resp cb ≈-refl) ⟩
      d ∘ (id ∘ a)         ≈⟨ ∘-resp ≈-refl identityˡ ⟩
      d ∘ a                ≈⟨ da ⟩
      id                   ∎

  -- A terminal object has exactly one morphism from every object, and two
  -- terminal objects are isomorphic.
  record Terminal (T : Obj) : Set (o ⊔ h) where
    field
      !      : ∀ {A} → A ⇒ T
      unique : ∀ {A} (f : A ⇒ T) → f ≈ !

  terminal-unique : ∀ {T U} → Terminal T → Terminal U → T ≅ U
  terminal-unique t u = record
    { to = Terminal.! u ; from = Terminal.! t
    ; from∘to = ≈-trans (Terminal.unique t _) (≈-sym (Terminal.unique t id))
    ; to∘from = ≈-trans (Terminal.unique u _) (≈-sym (Terminal.unique u id)) }

------------------------------------------------------------------------
-- Functors and natural transformations

record Functor {o h o′ h′ : Level} (𝒞 : Category o h) (𝒟 : Category o′ h′) :
               Set (o ⊔ h ⊔ o′ ⊔ h′) where
  private
    module C = Category 𝒞
    module D = Category 𝒟
  field
    F₀    : C.Obj → D.Obj
    F₁    : ∀ {A B} → A C.⇒ B → F₀ A D.⇒ F₀ B
    F-id  : ∀ {A} → F₁ (C.id {A}) D.≈ D.id
    F-∘   : ∀ {A B C} (f : A C.⇒ B) (g : B C.⇒ C) → F₁ (g C.∘ f) D.≈ F₁ g D.∘ F₁ f
    F-≈   : ∀ {A B} {f g : A C.⇒ B} → f C.≈ g → F₁ f D.≈ F₁ g

-- Functors compose, and the identity is a functor.
Id : ∀ {o h} (𝒞 : Category o h) → Functor 𝒞 𝒞
Id 𝒞 = record { F₀ = λ A → A ; F₁ = λ f → f ; F-id = ≈-refl
              ; F-∘ = λ _ _ → ≈-refl ; F-≈ = λ p → p }
  where open Category 𝒞 using (≈-refl)

_○_ : ∀ {o₁ h₁ o₂ h₂ o₃ h₃} {𝒞 : Category o₁ h₁} {𝒟 : Category o₂ h₂} {ℰ : Category o₃ h₃} →
      Functor 𝒟 ℰ → Functor 𝒞 𝒟 → Functor 𝒞 ℰ
_○_ {ℰ = ℰ} G F = record
  { F₀ = λ A → G.F₀ (F.F₀ A)
  ; F₁ = λ f → G.F₁ (F.F₁ f)
  ; F-id = E.≈-trans (G.F-≈ F.F-id) G.F-id
  ; F-∘ = λ f g → E.≈-trans (G.F-≈ (F.F-∘ f g)) (G.F-∘ (F.F₁ f) (F.F₁ g))
  ; F-≈ = λ p → G.F-≈ (F.F-≈ p) }
  where
  module F = Functor F
  module G = Functor G
  module E = Category ℰ

-- A natural transformation: a family of morphisms that commutes with the
-- action of both functors on morphisms.
record NatTrans {o h o′ h′ : Level} {𝒞 : Category o h} {𝒟 : Category o′ h′}
                (F G : Functor 𝒞 𝒟) : Set (o ⊔ h ⊔ h′) where
  private
    module C = Category 𝒞
    module D = Category 𝒟
    module F = Functor F
    module G = Functor G
  field
    η       : ∀ A → F.F₀ A D.⇒ G.F₀ A
    natural : ∀ {A B} (f : A C.⇒ B) → η B D.∘ F.F₁ f D.≈ G.F₁ f D.∘ η A

-- Natural transformations compose vertically.
_●_ : ∀ {o h o′ h′} {𝒞 : Category o h} {𝒟 : Category o′ h′} {F G H : Functor 𝒞 𝒟} →
      NatTrans G H → NatTrans F G → NatTrans F H
_●_ {𝒟 = 𝒟} {F} {G} {H} β α = record
  { η = λ A → β.η A ∘ α.η A
  ; natural = λ f →
      (β.η _ ∘ α.η _) ∘ F.F₁ f   ≈⟨ assoc ⟩
      β.η _ ∘ (α.η _ ∘ F.F₁ f)   ≈⟨ ∘-resp ≈-refl (α.natural f) ⟩
      β.η _ ∘ (G.F₁ f ∘ α.η _)   ≈⟨ ≈-sym assoc ⟩
      (β.η _ ∘ G.F₁ f) ∘ α.η _   ≈⟨ ∘-resp (β.natural f) ≈-refl ⟩
      (H.F₁ f ∘ β.η _) ∘ α.η _   ≈⟨ assoc ⟩
      H.F₁ f ∘ (β.η _ ∘ α.η _)   ∎ }
  where
  module α = NatTrans α
  module β = NatTrans β
  module F = Functor F
  module G = Functor G
  module H = Functor H
  open Category 𝒟 using (_∘_; ≈-refl; ≈-sym; assoc; ∘-resp)
  open Theory 𝒟 using (_≈⟨_⟩_; _∎)

------------------------------------------------------------------------
-- The category of types

-- Types and functions, with functions identified when they agree on
-- every argument.
Types : Category (lsuc lzero) lzero
Types = record
  { Obj = Set ; _⇒_ = λ A B → A → B ; _≈_ = λ f g → ∀ x → f x ≡ g x
  ; id = λ x → x ; _∘_ = λ g f x → g (f x)
  ; ≈-refl = λ _ → refl ; ≈-sym = λ p x → sym (p x)
  ; ≈-trans = λ p q x → trans (p x) (q x)
  ; ∘-resp = λ {_} {_} {_} {f} p q x → trans (cong f (q x)) (p _)
  ; identityˡ = λ _ → refl ; identityʳ = λ _ → refl ; assoc = λ _ → refl }

-- The unit type is terminal, and pairs are products.
⊤-terminal : Theory.Terminal Types ⊤
⊤-terminal = record { ! = λ _ → tt ; unique = λ f x → refl }

record _×_ (A B : Set) : Set where
  constructor _,ˣ_
  field
    π₁ : A
    π₂ : B

open _×_ using (π₁; π₂)

⟨_,_⟩ : ∀ {X A B : Set} → (X → A) → (X → B) → X → A × B
⟨ f , g ⟩ x = f x ,ˣ g x

-- The pairing is the only map whose projections are f and g.
pair-unique : ∀ {X A B : Set} (f : X → A) (g : X → B) (k : X → A × B) →
              (∀ x → π₁ (k x) ≡ f x) → (∀ x → π₂ (k x) ≡ g x) → ∀ x → k x ≡ ⟨ f , g ⟩ x
pair-unique f g k p q x = cong₂ _,ˣ_ (p x) (q x)

------------------------------------------------------------------------
-- Functors on types: Maybe and List

mapMaybe : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapMaybe f nothing  = nothing
mapMaybe f (just x) = just (f x)

MaybeF : Functor Types Types
MaybeF = record
  { F₀ = Maybe ; F₁ = mapMaybe
  ; F-id = λ { nothing → refl ; (just x) → refl }
  ; F-∘ = λ f g → λ { nothing → refl ; (just x) → refl }
  ; F-≈ = λ p → λ { nothing → refl ; (just x) → cong just (p x) } }

mapList : ∀ {A B : Set} → (A → B) → List A → List B
mapList f []       = []
mapList f (x ∷ xs) = f x ∷ mapList f xs

mapList-id : ∀ {A : Set} (xs : List A) → mapList (λ x → x) xs ≡ xs
mapList-id []       = refl
mapList-id (x ∷ xs) = cong (x ∷_) (mapList-id xs)

mapList-∘ : ∀ {A B C : Set} (f : A → B) (g : B → C) (xs : List A) →
            mapList (λ x → g (f x)) xs ≡ mapList g (mapList f xs)
mapList-∘ f g []       = refl
mapList-∘ f g (x ∷ xs) = cong (g (f x) ∷_) (mapList-∘ f g xs)

mapList-≈ : ∀ {A B : Set} {f g : A → B} → (∀ x → f x ≡ g x) → ∀ xs → mapList f xs ≡ mapList g xs
mapList-≈ p []       = refl
mapList-≈ p (x ∷ xs) = cong₂ _∷_ (p x) (mapList-≈ p xs)

ListF : Functor Types Types
ListF = record { F₀ = List ; F₁ = mapList ; F-id = mapList-id
               ; F-∘ = mapList-∘ ; F-≈ = mapList-≈ }

-- Natural transformations between them: a Maybe is a list of at most one
-- element, and the head of a list is a Maybe.
toList : NatTrans MaybeF ListF
toList = record
  { η = λ { A nothing → [] ; A (just x) → x ∷ [] }
  ; natural = λ f → λ { nothing → refl ; (just x) → refl } }

head : NatTrans ListF MaybeF
head = record
  { η = λ { A [] → nothing ; A (x ∷ xs) → just x }
  ; natural = λ f → λ { [] → refl ; (x ∷ xs) → refl } }

-- Going to a list and taking the head gives the Maybe back.
head∘toList : ∀ A (m : Maybe A) → NatTrans.η (head ● toList) A m ≡ m
head∘toList A nothing  = refl
head∘toList A (just x) = refl

------------------------------------------------------------------------
-- The Yoneda lemma, for functors from types to types

-- Natural transformations from Hom(A, −) to F correspond to elements of
-- F A. The correspondence evaluates a transformation at the identity, and
-- turns an element into the transformation f ↦ F f a.
module Yoneda (F : Functor Types Types) (A : Set) where
  open Functor F using (F₀; F₁; F-id; F-∘)

  -- Hom(A, −) itself is a functor only up to function extensionality, so
  -- the correspondence is stated for families of functions, pointwise.

  to : (∀ X → (A → X) → F₀ X) → F₀ A
  to α = α A (λ x → x)

  from : F₀ A → ∀ X → (A → X) → F₀ X
  from a X f = F₁ f a

  -- from a is natural: F (g ∘ f) a ≡ F g (F f a).
  from-natural : ∀ a {X Y} (f : A → X) (g : X → Y) → from a Y (λ x → g (f x)) ≡ F₁ g (from a X f)
  from-natural a f g = F-∘ f g a

  -- Evaluating at the identity recovers the element.
  to-from : ∀ a → to (from a) ≡ a
  to-from a = F-id a

  -- A natural family is determined by its value at the identity.
  from-to : (α : ∀ X → (A → X) → F₀ X) →
            (∀ {X Y} (f : A → X) (g : X → Y) → α Y (λ x → g (f x)) ≡ F₁ g (α X f)) →
            ∀ X (f : A → X) → from (to α) X f ≡ α X f
  from-to α natural X f = sym (natural (λ x → x) f)

-- For the Maybe functor and the one-element type, the element just tt
-- corresponds to the family f ↦ just (f tt), and back.
open Yoneda MaybeF ⊤ using () renaming (to to yoneda-to; from to yoneda-from)

round-trip : yoneda-to (yoneda-from (just tt)) ≡ just tt
round-trip = refl

family : yoneda-from (just tt) (Maybe ⊤) (λ _ → nothing) ≡ just nothing
family = refl
