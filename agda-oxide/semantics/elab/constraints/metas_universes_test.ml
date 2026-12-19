let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check a family universe using a bound on its inferred type"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source result =
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Sigma using (Σ; _,_)
record App {i j k : Level} (F : Set i) (A : Set j)
           (B : Σ F (λ _ → A) → Set k) : Set (i ⊔ j ⊔ k) where
  field run : (f : F) (x : A) → B (f , x)
open App ⦃ ... ⦄
instance
  apply : ∀ {i j} {A : Set i} {B : Set j} → App (A → B) A (λ _ → B)
  apply .run f x = f x
  appPair : ∀ {i j k u} {X : Set i} {A : Set j}
          {B : Σ X (λ _ → A) → Set k} {P : X → Set u} →
          ⦃ App X A B ⦄ → App (Σ X P) A (λ w → B (Σ.fst (Σ.fst w) , Σ.snd w))
  appPair .run (f , p) x = run f x
postulate
  T : ∀ {i} → Set i → Set i
  project : ∀ {i} {P : Set i} → T P → P
  D : ∀ {i} → Set i → Set i
  fn : ∀ {i} {P : Set i} → Σ (D (T P) → T (D P)) (λ _ → D P)
value : ∀ {i j} {A : Set i} {B : A → Set j} → D (T (Σ A B)) → D |}
        ^ result ^ {|
value x = project (run fn x)
|}
      in
      accepts ~bare:true ~options (source "(Σ A B)");
      rejects ~bare:true ~options (source "A") "No instance of type App");
  it "should leave the level open when only proofs supply the bounds" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      rejects ~bare:true ~options
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
select : (i j : Level) {k : Level} →
         ((i ⊔ j) ⊔ k) ≡ (i ⊔ j) → (k ⊔ (j ⊔ i)) ≡ k → Level
select i j {k} _ _ = k
value : Level → Level → Level
value i j = select i j refl refl
|}
        "unsolved metavariable")
