let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head application" @@ fun it ->
  it
    "should infer endpoints through application before checking an inverse \
     field" (fun () ->
      let source inv =
        Printf.sprintf
          {|
{-# OPTIONS --cubical --lossy-unification #-}
module test where
open import Agda.Builtin.Cubical.Path using (_≡_)

record Cat : Set₁ where
  field Obj : Set
        Hom : Obj → Obj → Set
        _⋆_ : ∀ {x y z} → Hom x y → Hom y z → Hom x z

record Iso (A B : Set) : Set where
  field fun : A → B
        inv : B → A
        sec : (x : B) → fun (inv x) ≡ x

record Space : Set₁ where
  constructor space
  field carrier : Set

postulate
  lift : {X Y : Space} → Space.carrier X ≡ Space.carrier Y → X ≡ Y
  path : {A B : Set} → Iso A B → A ≡ B
  goal : {A : Set} (x y : A) → x ≡ y

apply : {A : Set₁} {B : A → Set₁} → ((x : A) → B x) → (x : A) → B x
apply f x = f x

module _ (c : Cat) where
  module C = Cat c
  test : {x y z : C.Obj} → C.Hom y z → C.Hom z y → space (C.Hom x y) ≡ space (C.Hom x z)
  test f g = apply lift (path λ {
    .Iso.fun → C._⋆ f ;
    .Iso.inv → C._⋆ %s ;
    .Iso.sec _ → goal _ _ })
|}
          inv
      in
      accepts ~bare:true (source "g");
      rejects ~bare:true (source "f") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should check a dependent result against its written index" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tag (n : Nat) : Set where
  tag : Tag n

move : (n : Nat) → Tag n → Tag (suc n)
move n x = tag

result : Tag %s
result = move zero tag
|}
          result
      in
      accepts ~bare:true (source "(suc zero)");
      rejects ~bare:true (source "zero") "!=<")
