let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer the universe of a section from both record endpoints"
    (fun () ->
      let check eval_mode max_steps body =
        let source =
          {|
{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

record O (a : Level) : Set (lsuc a) where
  constructor box
  field T : Set a

data U (a : Level) : Set a where

unit : {a : Level} → O a
unit {a} = box (U a)

_⊑_ : {a b : Level} → O a → O b → Set (a ⊔ b)
A ⊑ B = O.T A → O.T B

transport : {a b : Level} {X : Set a} (A : X → Set b) {x y : X}
          → x ≡ y → A x → A y
transport A refl z = z

apply : {a : Level} (x : O a) → x ⊑ x → x ⊑ x
apply x k = k

module _ {a : Level} (e : (x y : O a) → x ≡ y) where
  β : O a
  β = unit

|}
          ^ body
        in
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
          (Source.of_string source)
      in
      let transfer result =
        "  f : β ⊑ β → " ^ result
        ^ {|
  f k = transport (unit ⊑_) (e unit β) k
|}
      in
      let inferred =
        {|  f : β ⊑ β → β ⊑ β
  f k = apply unit (transport (unit ⊑_) (e unit β) k)
|}
      in
      let ambiguous =
        {|  level : {b : Level} → (O a → Set b) → Level
  level {b} _ = b

  f : Level
  f = level (unit ⊑_)
|}
      in
      List.iter
        (fun mode ->
          let correct = transfer "β ⊑ β" in
          Test.require
            (Result.is_ok (check mode 10_000 correct))
            "did not recover the section's universe";
          Test.require
            (Result.is_ok (check mode 10_000 inferred))
            "missed a level fixed by the enclosing application";
          let failure steps body =
            (Result.get_error (check mode steps body)).kind
          in
          Test.assert_eq ~expected:Check.Typing
            (failure 10_000 (transfer "unit {lsuc a} ⊑ β"));
          Test.assert_eq ~expected:Check.Typing (failure 10_000 ambiguous);
          Test.assert_eq ~expected:Check.Resource (failure 100 correct))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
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
