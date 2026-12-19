let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should keep the sort of a constructor argument open until a level is \
     supplied" (fun () ->
      let source argument =
        {|
data List (A : Set) : Set where
  [] : List A
P : ∀ {a} → Set a → Set a
P A = A → A
data T : Set₁ where
  t : ∀ {A K} → (A → K) → |}
        ^ argument ^ "List A → T\n"
      in
      accepts ~bare:true (source "P K → ");
      rejects ~bare:true (source "") "unsolved metavariable");
  it "should infer a successor level from a transported family" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let prelude =
        {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Unit
transport : ∀ {ℓ} {A B : Set ℓ} → A ≡ B → A → B
transport p a = primTransp (λ i → p i) i0 a
P : ∀ {ℓ} (A : ⊤ → Set ℓ) → ((b : ⊤) → A b) → A tt
P A f = f tt
|}
      in
      let signature =
        "test : ∀ {ℓ} (A : ⊤ → Set ℓ) → ((b : ⊤) → A b) → A tt\n"
      in
      let body =
        " = transport (λ i → (A : ⊤ → Set _) → ((b : ⊤) → A b) → A tt) "
      in
      accepts ~options ~bare:true (prelude ^ signature ^ "test" ^ body ^ "P");
      rejects ~options ~bare:true
        (prelude ^ signature ^ "test {ℓ}" ^ body ^ "(P {lsuc ℓ})")
        "!=";
      rejects ~options ~bare:true
        (prelude ^ "test" ^ body ^ "P")
        "unsolved metavariable");
  it "should infer level pairs only after stronger equations settle" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let graded join =
        {|
open import Agda.Builtin.Sigma using (Σ)
open import Agda.Primitive using (Level; lsuc; _⊔_)

Ring : (ℓ : Level) → Set (lsuc ℓ)
Ring ℓ = Σ (Set ℓ) (λ X → X)

record S {i j : Level} (R : Ring (i ⊔ j)) : Set (lsuc (i ⊔ j)) where
  field
    A : Set i
    B : A → Set j

Graded : ∀ i j → Set (lsuc (i ⊔ j))
Graded i j = Σ (Ring (|}
        ^ join ^ {|)) (λ R → S R)
|}
      in
      let witness levels =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)
witness : ∀ i j → Graded i j ≡ Σ (Ring (i ⊔ j)) (λ R → S |}
        ^ levels ^ {| R)
witness i j _ = Graded i j
|}
      in
      accepts ~bare:true ~options (graded "i ⊔ j" ^ witness "{i} {j}");
      accepts ~bare:true ~options (graded "j ⊔ i" ^ witness "{j} {i}");
      rejects ~bare:true ~options (graded "i ⊔ j" ^ witness "{j} {i}") "!=";
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        (graded "i ⊔ j") "unsolved metavariable");
  it "should keep a rigid level while strengthening past an unused binder"
    (fun () ->
      (* Reduced from TypeTopology's UF.Size. The level of the relation
         under the pair is still open when the unused binder b closes.
         Replacing the whole join there would lose lsuc a, and the binder
         for a would then strengthen the type into a small universe. *)
      let source universe telescope carrier =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_; Setω)
open import Agda.Builtin.Sigma using (Σ)
open import Agda.Builtin.Equality using (_≡_)

_∼_ : {a b : Level} {X : Set a} {A : X → Set b}
    → ((x : X) → A x) → ((x : X) → A x) → Set (a ⊔ b)
f ∼ g = ∀ x → f x ≡ g x

goal : %s
goal = %s {X : %s} → Σ (X → X) (λ h → h ∼ h)
|}
          universe telescope carrier
      in
      accepts (source "Setω" "{a b : Level}" "Set a");
      accepts (source "Setω" "{b a : Level}" "Set a");
      accepts (source "Set₁" "{b : Level}" "Set");
      rejects (source "Set₁" "{a b : Level}" "Set a") "!=<";
      rejects (source "Setω" "{b : Level}" "Set") "!=<");
  it "should give an untyped binder the type Level from a clause body"
    (fun () ->
      (* Reduced from TypeTopology's WeaklyCompactTypes. Under
         --level-universe, Level lives in LevelUniv, outside the universe
         that the binder's unknown type was first given. *)
      let options = "{-# OPTIONS --level-universe #-}\n" in
      let source body =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level)

record One {l : Level} : Set l where
  constructor ⋆

g : ∀ {u w} (X : Set u) → Set u
%s
|}
          body
      in
      accepts ~options
        (source
           "g {u} {w} X = h (⋆ {w})\n where\n  h : One {w} → Set u\n  h _ = X");
      rejects ~options (source "g {u} {w} X = X") "unsolved");
  it "should keep open levels free when a monad law's binders close" (fun () ->
      (* Reduced from stdlib-classes' Class.Monad.Core. Equating only the
         open atoms with the outer level fixed the level of the law's
         results too early, so the hidden argument of return stayed
         unsolved. *)
      accepts
        {|
open import Agda.Primitive using (Level; Setω)

Level↑ = Level → Level

variable
  ℓ ℓ′ : Level
  ℓ↑ : Level↑

Type↑ : Level↑ → Setω
Type↑ ℓ↑ = ∀ {ℓ} → Set ℓ → Set (ℓ↑ ℓ)

record Monad (M : Type↑ ℓ↑) : Setω where
  field
    return : ∀ {A : Set ℓ} → A → M A
    _>>=_  : ∀ {A : Set ℓ} {B : Set ℓ′} → M A → (A → M B) → M B

open Monad ⦃ ... ⦄

record MonadLaws (M : Type↑ ℓ↑) ⦃ _ : Monad M ⦄ : Setω where
  field
    left : ∀ {A : Set ℓ} {B : Set ℓ′} → ∀ {a : A} {h : A → M B} →
      (return a >>= h) ≡ h a
|})
