let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should reconstruct a lifted unit in a pruned function body" (fun () ->
      let source eta carrier =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Primitive using (Level; _⊔_)
record Lift {a} (l : Level) (A : Set a) : Set (a ⊔ l) where
%s  constructor lift
  field lower : A
module D (a : Level) (F M : Set a → Set a) (eta : {A : Set a} → A → F A) where
  Stable : Set a → Set a
  Stable A = F A → A
  postulate law : {A : Set a} (s : Stable A) → (∀ x → s (eta x) ≡ x) → M A
  test : M (Lift a %s)
  test = law _ (λ x → refl)
|}
          eta carrier
      in
      accepts ~bare:true (source "" "⊤");
      rejects ~bare:true (source "" "Bool") "unsolved metavariable";
      rejects ~bare:true
        (source "  no-eta-equality\n" "⊤")
        "unsolved metavariable");
  it "should solve a pruned function body only at an empty eta record"
    (fun () ->
      let source declaration =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool)
|}
        ^ declaration
        ^ {|
data U : Set where
  u : U
unblock : (x : U) (P : U → Set) → P u → P x
unblock u _ p = p
postulate
  make : {A B : Set} (f : A → B) (g : B → A) →
         (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → A → B
test : U → U → R
test x = make _ (λ _ → x) (λ _ → refl) (λ { u → unblock x (_≡ u) refl })
|}
      in
      accepts ~bare:true (source "record R : Set where\n  constructor r");
      let blocked decl =
        rejects ~bare:true (source decl) "unsolved metavariable"
      in
      blocked "record R : Set where\n  no-eta-equality\n  constructor r";
      blocked "record R : Set where\n  field bit : Bool";
      blocked "data R : Set where\n  r : R")
