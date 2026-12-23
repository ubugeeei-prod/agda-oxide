let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "relation probes" @@ fun it ->
  it
    "should replay a relation operand only when its tactic blocks on that \
     relation" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source on_meta =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
data Either (A B : Set) : Set where
  right : B → Either A B
record Apply (F A : Set) (B : A → Set) : Set₁ where
  infixr 0 _$_
  field _$_ : F → (x : A) → B x
open Apply ⦃ ... ⦄
instance
  fun : ∀ {A : Set} {B : A → Set} → Apply ((x : A) → B x) A B
  fun ._$_ f x = f x
record Comp (P Q R : Bool → Bool → Set) : Set where
  infixr 30 _∙_
  field _∙_ : ∀ {x y z} → P x y → Q y z → R x z
open Comp ⦃ ... ⦄
postulate join : Comp _≡_ _≡_ _≡_
instance
  paths : Comp _≡_ _≡_ _≡_
  paths = join
Dummy : Bool → Bool → Set
Dummy _ _ = Bool
postulate both : Comp Dummy Dummy Dummy
instance
  bools : Comp Dummy Dummy Dummy
  bools = both
done : (x : Bool) → x ≡ x
done x i = x
macro
  inspect : Term → TC ⊤
  inspect h = withNormalisation true (bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ (con _ _) ∷ _ ∷ [])) → bindTC (quoteTC (done true)) (unify h)
    (meta m _) → |}
        ^ on_meta
        ^ {|
    _ → typeError (strErr "missing endpoint" ∷ []))
goal : Either Bool (true ≡ true)
goal = right $ inspect ∙ done true
|}
      in
      accepts ~options ~bare:true (source "blockOnMeta m");
      rejects ~options ~bare:true
        (source {|typeError (strErr "open relation" ∷ [])|})
        "a metaprogram that inspects a withheld reflection")
