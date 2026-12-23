let accepts, rejects = Source_cases.(accepts, rejects)
let classes = Instances_class_sources_test.classes

let register it =
  it "should fill the instance arguments of a candidate recursively" (fun () ->
      let lists =
        {|
instance
  eqList : {A : Set} → {{Eq A}} → Eq (List A)
  eqList = record { eq = eqListBy }
|}
      in
      accepts
        (classes ^ lists
       ^ {|
different : ((1 ∷ 2 ∷ []) == (1 ∷ [])) ≡ false
different = refl
|});
      rejects
        (classes ^ lists
       ^ {|
wrong : ((1 ∷ 2 ∷ []) == (1 ∷ 2 ∷ [])) ≡ false
wrong = refl
|})
        "!=<");
  it "should reject a goal that two candidates solve" (fun () ->
      rejects
        (classes
       ^ {|
instance
  eqNat′ : Eq ℕ
  eqNat′ = record { eq = λ _ _ → true }

choice : Bool
choice = 1 == 2
|}
        )
        "Resolve instance argument");
  it "should cut off a looping candidate at the search depth" (fun () ->
      rejects
        (classes
       ^ {|
postulate X : Set

instance
  loop : {A : Set} → {{Eq A}} → Eq A
  loop {{e}} = e

needed : Eq X
needed = it
|}
        )
        "instance search depth exhausted");
  it "should search the instance arguments of candidates when backtracking"
    (fun () ->
      let membership =
        classes
        ^ {|
postulate
  _∈_ : {A : Set} (x : A) → List A → Set
  instance
    here : {A : Set} {x : A} {xs : List A} → x ∈ (x ∷ xs)
    there : {A : Set} {x y : A} {xs : List A} → {{x ∈ xs}} → x ∈ (y ∷ xs)

found : 3 ∈ (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
found = it
|}
      in
      rejects membership "Resolve instance argument";
      accepts ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        membership;
      rejects ~options:"{-# OPTIONS --backtracking-instance-search #-}\n"
        (membership ^ "missing : 5 ∈ (1 ∷ [])\nmissing = it\n")
        "No instance of type");
  it "should search under the hidden binders of an instance goal" (fun () ->
      accepts
        {|
record Default (A : Set) : Set where
  field default : A

instance
  dFun : {A : Set} → Default (A → ℕ)
  dFun = record { default = λ _ → 1 }

use : {{d : {A : Set} → Default (A → ℕ)}} → ℕ
use {{d}} = Default.default (d {ℕ}) 0

hiddenGoal : use ≡ 1
hiddenGoal = refl
|});
  it "should refuse an instance goal that has no class head" (fun () ->
      rejects "f : {{n : ℕ → ℕ}} → ℕ\nf {{n}} = n 0\ng : ℕ\ng = f\n"
        "instance search needs a goal whose type is a datatype, record, \
         postulate, or variable";
      rejects "f : {{s : Set}} → ℕ\nf = 0\ng : ℕ\ng = f\n"
        "instance search needs a goal whose type is a datatype, record, \
         postulate, or variable")
