let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should refine a nested point without solving its carrier" (fun () ->
      let source ?(inner = "") ?(outer = "") body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
record Pointed : Set₁ where
%s  constructor pt
  field Carrier : Set
        point : Carrier
open Pointed using (Carrier; point)
record Bundle : Set₁ where
%s  constructor box
  field base : Pointed
        tag : Carrier base
open Bundle using (base; tag)
%s
|}
          inner outer body
      in
      let equation = "point (base n) ≡ f x" in
      let test premise conclusion =
        Printf.sprintf
          {|test : (n : Bundle) (f : Nat → Carrier (base n)) (x : Nat) →
       %s → %s
test n f x refl = refl|}
          premise conclusion
      in
      let rebuild =
        test equation "n ≡ box (pt (Carrier (base n)) (f x)) (tag n)"
      in
      accepts ~bare:true (source rebuild);
      accepts ~bare:true (source (test "f x ≡ point (base n)" equation));
      rejects ~bare:true (source (test equation "tag n ≡ f x")) "!=<";
      rejects ~bare:true
        (source (test equation "point (base n) ≡ f (suc x)"))
        "!=<";
      let no_eta = "  no-eta-equality\n" in
      let stuck = "cannot decide whether the constructor refl applies" in
      let carrier =
        {|data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B
test : (p : Bundle) → Carrier (base p) ≡ Sum Nat Nat → Sum Nat Nat
test p refl = tag p|}
      in
      accepts ~bare:true (source carrier);
      rejects ~bare:true (source ~inner:no_eta carrier) stuck;
      rejects ~bare:true (source ~outer:no_eta carrier) stuck;
      rejects ~bare:true (source ~inner:no_eta rebuild) stuck;
      rejects ~bare:true (source ~outer:no_eta rebuild) stuck;
      rejects ~bare:true
        (source
           {|test : (n : Bundle) (f : point (base n) ≡ tag n → Carrier (base n))
          (x : point (base n) ≡ tag n) → point (base n) ≡ f x → point (base n) ≡ f x
test n f x refl = refl|})
        stuck;
      rejects ~bare:true
        (source
           {|test : (n : Bundle) (f : Nat → Carrier (base n)) (x : Nat) →
       point (base n) ≡ f x → point (base n) ≡ f x → point (base n) ≡ f x
test n f x refl refl = refl|})
        "without K");
  it "should refine a nested relation along a map and retain the tag" (fun () ->
      let source ?(options = "") ?(quantity = "") ?(input = "")
          ?(evidence = "_") ?(inner = "") ?(outer = "") ?(target = "Y")
          ?(relation = "pull") ?(tag = "(tag (structure X))") equation =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Relation (A : Set) : Set₁ where
%s  constructor rel
  field
    hom : A → A → Set
    %stag : Nat

record Space : Set₁ where
%s  constructor space
  field
    carrier : Set
    structure : Relation carrier

open Relation using (hom; tag)
open Space using (carrier; structure)

witness : (%sn : Nat) → n ≡ n
witness n = refl

module _ (X Y : Space) (F : carrier X → carrier %s) where
  pull : carrier X → carrier X → Set
  pull = λ x y → hom (structure %s) (F x) (F y)

  recover : (%s) →
    X ≡ space (carrier X) (rel %s %s)
  recover refl = refl

  observe : (%s) → tag (structure X) ≡ tag (structure X)
  observe refl = witness %s
|}
          options inner quantity outer input target target equation relation tag
          equation evidence
      in
      let forward = "hom (structure X) ≡ pull" in
      accepts ~bare:true (source forward);
      accepts ~bare:true (source "pull ≡ hom (structure X)");
      rejects ~bare:true (source ~tag:"(suc (tag (structure X)))" forward) "!=<";
      rejects ~bare:true (source ~relation:"(λ x y → pull y x)" forward) "!=<";
      let erased = source ~options:"--erasure" ~quantity:"@0 " in
      accepts ~bare:true (erased ~input:"@0 " forward);
      rejects ~bare:true (erased forward) "uses an erased definition";
      rejects ~bare:true
        (erased ~evidence:"(tag (structure X))" forward)
        "declared erased";
      let rigid = "  no-eta-equality\n" in
      let stuck = "cannot decide whether the constructor refl applies" in
      rejects ~bare:true (source ~inner:rigid forward) stuck;
      rejects ~bare:true (source ~outer:rigid forward) stuck;
      rejects ~bare:true (source ~target:"X" forward) stuck);
  it "should refine a nested equality after equating its endpoints" (fun () ->
      let source equation result patterns =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

record Fiber (f : Nat → Nat) (x : Nat) : Set where
  constructor atPoint
  field
    other : Nat
    path : f x ≡ f other
record Pullback (f : Nat → Nat) : Set where
  constructor pair
  field
    first : Nat
    rest : Fiber f first
open Fiber using (other; path)
open Pullback using (first; rest)

ap : (f : Nat → Nat) {x y : Nat} → x ≡ y → f x ≡ f y
ap f refl = refl

module _ (f : Nat → Nat) (t : Pullback f) where
  rebuild : (p : first t ≡ other (rest t)) →
    %s → %s
  rebuild refl %s = refl

|}
          equation result patterns
      in
      let equation = "ap f p ≡ path (rest t)" in
      let result = "t ≡ pair (first t) (atPoint (first t) refl)" in
      let law =
        {|
law : (f : Nat → Nat) (n : Nat) →
  rebuild f (pair n (atPoint n refl)) refl refl ≡ refl
law f n = refl
|}
      in
      accepts ~bare:true (source equation result "refl" ^ law);
      accepts ~bare:true (source "path (rest t) ≡ ap f p" result "refl" ^ law);
      rejects ~bare:true
        (source equation "first t ≡ suc (first t)" "refl")
        "!=<";
      rejects ~bare:true
        (source (equation ^ " → " ^ equation) result "refl refl")
        "without K");
  it "should require eta in both records before refining a nested proof"
    (fun () ->
      let source inner outer =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

record Fiber (x : Nat) : Set where
%s  constructor atPoint
  field
    other : Nat
    path : x ≡ x
record Pullback : Set where
%s  constructor pair
  field
    first : Nat
    rest : Fiber first
open Fiber using (other; path)
open Pullback using (first; rest)

rebuild : (t : Pullback) → path (rest t) ≡ refl →
  t ≡ pair (first t) (atPoint (other (rest t)) refl)
rebuild t refl = refl

|}
          inner outer
      in
      let rigid = "  no-eta-equality\n" in
      let blocked = "cannot decide whether the constructor refl applies" in
      accepts ~bare:true (source "" "");
      rejects ~bare:true (source rigid "") blocked;
      rejects ~bare:true (source "" rigid) blocked);
  it "should refine a nested projection from an earlier sibling" (fun () ->
      let source equality result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data At : Nat → Set where
  point : (n : Nat) → At n
Pack : Set
Pack = Σ Nat (λ x → Σ Nat (λ y → Σ (At y) (λ _ → %s)))
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
swap : (p : Pack) → At (%s)
swap = λ (x , y , w , eq) → case eq of λ { refl → w }
|}
          equality result
      in
      let computes =
        {|
law : swap (zero , zero , point zero , refl) ≡ point zero
law = refl
|}
      in
      accepts ~bare:true (source "x ≡ y" "fst p" ^ computes);
      accepts ~bare:true (source "y ≡ x" "fst p" ^ computes);
      rejects ~bare:true (source "x ≡ y" "suc (fst p)") "!=<";
      rejects ~bare:true (source "y ≡ y" "fst p")
        "cannot eliminate the reflexive equation";
      rejects ~bare:true
        (source "y ≡ suc y" "fst p")
        "cannot decide whether the constructor refl applies");
  it "should leave a nested projection of a no-eta record rigid" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Nat using (Nat)
record Inner (x : Nat) : Set where
  no-eta-equality
  constructor hold
  field
    index : Nat
    proof : x ≡ index
open Inner using (index; proof)
Pack : Set
Pack = Σ Nat Inner
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
bad : Pack → Nat
bad p = case proof (snd p) of λ { refl → index (snd p) }
|}
        "cannot decide whether the constructor refl applies")
