let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head records" @@ fun it ->
  it "should infer hidden arguments of a projected map from a later record"
    (fun () ->
      let source carrier image =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Primitive

E : {a b : Level} → Set a → Set b → Set (a ⊔ b)
E A B = Σ (A → B) (λ _ → Nat)

T = Σ ({x y : Nat} → x ≡ y → x ≡ y) (λ _ → Nat)

law : ({x y : Nat} → x ≡ y → x ≡ y) → Set
law F = F {zero} {zero} refl ≡ refl

postulate
  use : {B : Set} (C : B → Set) (e : E Nat B) → Σ B C
  pack : E Nat %s

test : Σ T (λ t → law (λ f → fst t f))
test = use (λ t → law (λ f → %s)) pack
|}
          carrier image
      in
      accepts ~bare:true (source "T" "fst t f");
      rejects ~bare:true (source "T" "f") "!=<";
      rejects ~bare:true (source "Nat" "fst t f") "!=<");
  it "should infer the forward map before checking the two inverse laws"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

postulate op : {A : Set} {x y : A} → x ≡ y → y ≡ y

Iso : {A B : Set} → (A → B) → Set
Iso {A} {B} f = Σ (Σ (B → A) (λ g → (x : B) → f (g x) ≡ x))
                (λ _ → Σ (B → A) (λ g → (x : A) → g (f x) ≡ x))

prove : {A B : Set} {f : A → B} (g : B → A) →
        ((x : B) → f (g x) ≡ x) → ((x : A) → g (f x) ≡ x) → Iso f
prove g h k = (g , h) , (g , k)

module _ (T : Σ Set (λ A → A)) where
  X = Σ (fst T) (λ a → a ≡ snd T)
  Y = Σ (snd T ≡ snd T) (λ _ → Nat)
  F : X → Y
  F (a , p) = op p , zero
  G : Y → X
  G (q , r) = snd T , q

  postulate
    h : (x : Y) → F (G x) ≡ %s
    k : (x : X) → G (F x) ≡ %s

  test : Iso F
  test = prove G h k
|}
          left right
      in
      accepts ~bare:true (source "x" "x");
      rejects ~bare:true (source "F (G x)" "x") "!=<";
      rejects ~bare:true (source "x" "G (F x)") "!=<");
  it
    "should check record fields in dependency order despite reversed \
     assignments" (fun () ->
      let source element =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero)

record Pair : Set₁ where
  field
    carrier : Set
    element : carrier

value : Pair
value = record { element = %s ; carrier = Nat }
|}
          element
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "true") "!=<")
