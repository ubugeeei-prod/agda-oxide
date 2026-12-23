let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve erasure when a local pair split waits for its use"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical --erasure #-}\n" in
      let source result use quantity body =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; true)
record Box (A : Set) : Set where
  constructor box
  field @0 val : A
test : %s
test = %s where
  %sgo : Σ Bool _ → Bool
  go (x , box y) = %s
|}
          result use quantity body
      in
      let plain = "Σ Bool (λ _ → Box Bool) → Bool" in
      let boxed = source ("Box (" ^ plain ^ ")") in
      let reject program = rejects ~bare:true ~options program in
      accepts ~bare:true ~options (boxed "box go" "@0 " "y");
      reject (boxed "box go" "" "y") "VariableIsErased";
      reject (source plain "go" "@0 " "y") "DefinitionIsErased";
      reject (boxed "box go" "@0 " "box y") "!=< Bool";
      reject (boxed "box (λ _ → true)" "@0 " "y") "cannot match");
  it "should retry a local split whose index moved to another helper" (fun () ->
      let source signature body proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data At : Nat → Set where
  here : ∀ {n} → At (suc n)

pass : ∀ {n} → (At n → Nat) → At n → Nat
pass f = f

test : %s
  where
    local : At _ → Nat
    local here = %s
    next = pass local
%s
|}
          signature body proof
      in
      let used = source "At (suc zero) → Nat\ntest = next" in
      let proof = "law : test here ≡ zero\nlaw = refl" in
      accepts ~bare:true (used "zero" proof);
      rejects ~bare:true (used "suc zero" proof) "!=<";
      rejects ~bare:true (used "local here" "") "termination checking failed";
      rejects ~bare:true (used "_" "") "unsolved metavariable";
      rejects ~bare:true
        (source "Nat\ntest = zero" "zero" "")
        "cannot decide whether the constructor here applies");
  it "should retry a split whose local type family is still pending" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source body =
        Printf.sprintf
          {|
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
Obj : {ℓ : Level} → Set (lsuc ℓ)
Obj {ℓ} = Σ (Set ℓ) (λ X → Σ X (λ _ → X))
module _ {ℓ : Level} where
  check : (a : Obj {ℓ}) → Nat
  check a = run a (make a)
    where
    Ar : Obj → Set ℓ
    Ar (X , x , _) = Σ X (λ _ → X)
    make : (a : Obj) → Ar a
    make (X , x , y) = x , y
    run : (a : Obj) → Ar a → Nat
    run a (x , y) = %s
|}
          body
      in
      accepts ~options ~bare:true
        (source "0" ^ "proof : check (Nat , 0 , 0) ≡ 0\nproof = refl\n");
      let reject body = rejects ~options ~bare:true (source body) in
      reject "x" "!=< Nat";
      reject "_" "unsolved metavariable";
      reject "run a (x , y)" "termination checking failed for run";
      reject "check a" "termination checking failed for check");
  it "should infer the carrier of a local path before applying its motive"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source boundary =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
data Other : Set where
  one : Other
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl → {y : A} (p : x ≡ y) → P y p
J P d p = primTransp (λ i → P (p i) (λ j → p (primIMin i j))) i0 d
pt : One
pt = one
law : (p : pt ≡ pt) → |}
        ^ boundary ^ "\nlaw = f where\n  f : (p : one ≡ one) → " ^ boundary
        ^ "\n  f p i = J (λ { one q → refl ≡ q }) refl p i\n"
      in
      accepts ~bare:true ~options (source "refl ≡ p");
      rejects ~bare:true ~options (source "p ≡ refl") "at the endpoint i0");
  it "should infer a local split motive before checking its fibrancy" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source target first rest =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
test : (f : Nat → Nat) → Nat → |}
        ^ target
        ^ {|
test f n = disc (f n) (λ _ → f n) where
  disc : ∀ m → f n ≡ m → _
  disc zero b = |}
        ^ first ^ "\n" ^ rest
      in
      let suc body = "  disc (suc _) b = " ^ body ^ "\n" in
      accepts ~bare:true ~options (source "Bool" "true" (suc "false"));
      rejects ~bare:true ~options
        (source "SSet₁" "SSet" (suc "SSet"))
        "Cannot eliminate fibrant type";
      rejects ~bare:true ~options (source "Bool" "true" "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "Bool" "true" (suc "zero"))
        "Nat !=< Bool")
