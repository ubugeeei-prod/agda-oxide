module Example where

open import Agda.Primitive using (Level; lsuc; lzero; _⊔_)
open import Agda.Builtin.Nat using (suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- A category: objects, morphisms, an equivalence of parallel morphisms,
-- identities and composition, with the unit and associativity laws.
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
    ≈-trans   : ∀ {A B} {f g h : A ⇒ B} → f ≈ g → g ≈ h → f ≈ h
    ∘-resp    : ∀ {A B C} {f g : B ⇒ C} {h k : A ⇒ B} → f ≈ g → h ≈ k → f ∘ h ≈ g ∘ k
    identityˡ : ∀ {A B} {f : A ⇒ B} → id ∘ f ≈ f
    identityʳ : ∀ {A B} {f : A ⇒ B} → f ∘ id ≈ f
    assoc     : ∀ {A B C D} {f : A ⇒ B} {g : B ⇒ C} {h : C ⇒ D} →
                (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)

-- In any category, a morphism has at most one inverse:
-- g ≈ g ∘ (f ∘ h) ≈ (g ∘ f) ∘ h ≈ h.
inverse-unique : ∀ {o h} (𝒞 : Category o h) → let open Category 𝒞 in
                 ∀ {A B} {f : A ⇒ B} {g k : B ⇒ A} →
                 g ∘ f ≈ id → f ∘ k ≈ id → g ≈ k
inverse-unique 𝒞 left right =
  ≈-trans (≈-sym identityʳ)
  (≈-trans (∘-resp ≈-refl (≈-sym right))
  (≈-trans (≈-sym assoc)
  (≈-trans (∘-resp left ≈-refl) identityˡ)))
  where open Category 𝒞 using (≈-refl; ≈-sym; ≈-trans; ∘-resp; identityˡ; identityʳ; assoc)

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

-- A functor maps objects and morphisms, preserving identities,
-- composition, and the equivalence of morphisms.
record Functor {o h} (𝒞 𝒟 : Category o h) : Set (o ⊔ h) where
  open Category 𝒞 using () renaming (_⇒_ to _⇒₁_; _≈_ to _≈₁_; id to id₁; _∘_ to _∘₁_)
  open Category 𝒟 using () renaming (_⇒_ to _⇒₂_; _≈_ to _≈₂_; id to id₂; _∘_ to _∘₂_)
  field
    F₀     : Category.Obj 𝒞 → Category.Obj 𝒟
    F₁     : ∀ {A B} → A ⇒₁ B → F₀ A ⇒₂ F₀ B
    F-id   : ∀ {A} → F₁ (id₁ {A}) ≈₂ id₂
    F-∘    : ∀ {A B C} {f : A ⇒₁ B} {g : B ⇒₁ C} → F₁ (g ∘₁ f) ≈₂ F₁ g ∘₂ F₁ f
    F-resp : ∀ {A B} {f g : A ⇒₁ B} → f ≈₁ g → F₁ f ≈₂ F₁ g

-- Functors compose.
_∘F_ : ∀ {o h} {𝒞 𝒟 ℰ : Category o h} → Functor 𝒟 ℰ → Functor 𝒞 𝒟 → Functor 𝒞 ℰ
_∘F_ {ℰ = ℰ} G F = record
  { F₀ = λ A → G.F₀ (F.F₀ A) ; F₁ = λ f → G.F₁ (F.F₁ f)
  ; F-id = ≈-trans (G.F-resp F.F-id) G.F-id
  ; F-∘ = ≈-trans (G.F-resp F.F-∘) G.F-∘
  ; F-resp = λ p → G.F-resp (F.F-resp p) }
  where
  module F = Functor F
  module G = Functor G
  open Category ℰ using (≈-trans)

-- Maybe and List are functors on Types.
mapMaybe : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapMaybe f (just x) = just (f x)
mapMaybe f nothing  = nothing

MaybeF : Functor Types Types
MaybeF = record
  { F₀ = Maybe ; F₁ = mapMaybe
  ; F-id = λ { (just x) → refl ; nothing → refl }
  ; F-∘ = λ { (just x) → refl ; nothing → refl }
  ; F-resp = λ { p (just x) → cong just (p x) ; p nothing → refl } }

mapList : ∀ {A B : Set} → (A → B) → List A → List B
mapList f []       = []
mapList f (x ∷ xs) = f x ∷ mapList f xs

mapList-id : ∀ {A : Set} (xs : List A) → mapList (λ x → x) xs ≡ xs
mapList-id []       = refl
mapList-id (x ∷ xs) = cong (x ∷_) (mapList-id xs)

mapList-∘ : ∀ {A B C : Set} {f : A → B} {g : B → C} (xs : List A) →
            mapList (λ x → g (f x)) xs ≡ mapList g (mapList f xs)
mapList-∘ []       = refl
mapList-∘ {f = f} {g = g} (x ∷ xs) = cong (g (f x) ∷_) (mapList-∘ xs)

mapList-resp : ∀ {A B : Set} {f g : A → B} → (∀ x → f x ≡ g x) →
               ∀ xs → mapList f xs ≡ mapList g xs
mapList-resp p []       = refl
mapList-resp p (x ∷ xs) = cong₂ _∷_ (p x) (mapList-resp p xs)

ListF : Functor Types Types
ListF = record
  { F₀ = List ; F₁ = mapList
  ; F-id = mapList-id ; F-∘ = mapList-∘ ; F-resp = mapList-resp }

-- The composite functor maps inside lists of optional values.
ListMaybe : Functor Types Types
ListMaybe = ListF ∘F MaybeF

open Functor ListMaybe using (F₁)

lifted : F₁ suc (just 1 ∷ nothing ∷ just 41 ∷ []) ≡ just 2 ∷ nothing ∷ just 42 ∷ []
lifted = refl
