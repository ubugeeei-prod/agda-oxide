let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should carry the surviving fields of a refined pair into a with-function"
    (fun () ->
      let source ?(quantity = "") rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K --erasure #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

record Pointed : Set₁ where
  constructor pt
  field Carrier : Set
        point : Carrier
open Pointed
Two = Sum ⊤ ⊤

dec : (x : Two) → Sum (x ≡ left tt) (x ≡ right tt)
dec (left tt) = left refl
dec (right tt) = right refl

record Bundle : Set₁ where
  constructor box
  field base : Pointed
        %stag : Carrier base → Two
open Bundle

test : (p : Bundle) → Carrier (base p) ≡ Two → Carrier (base p)
test p refl with dec (tag p (left tt)) | dec (tag p (right tt))
... | left a | left b = point (base p)
... | _ | _ = %s
|}
          quantity rhs
      in
      accepts ~bare:true
        (source "tag p (point (base p))"
        ^ {|

id-test : test (box (pt Two (left tt)) (λ x → x)) refl ≡ left tt
id-test = refl

const-test : test (box (pt Two (right tt)) (λ _ → left tt)) refl ≡ right tt
const-test = refl
|}
        );
      rejects ~bare:true (source "tt") "!=<";
      rejects ~bare:true (source "a") "not in scope";
      rejects ~bare:true
        (source ~quantity:"@0 " "point (base p)")
        "DefinitionIsErased")
