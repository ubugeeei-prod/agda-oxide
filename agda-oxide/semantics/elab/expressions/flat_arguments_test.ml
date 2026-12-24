let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let cohesion = "{-# OPTIONS --cohesion #-}\n"
let split = "{-# OPTIONS --cohesion --flat-split #-}\n"

let prelude =
  {|
data Nat : Set where
  zero : Nat
  suc : Nat → Nat
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ
postulate
  A : Set
  P : A → Set
data Flat (@♭ X : Set) : Set where
  con : (@♭ x : X) → Flat X
|}

let unusable = "[VariableIsOfUnusableCohesion]"

let accepts ?(options = split) source =
  accepts ~bare:true ~options (prelude ^ source)

let rejects ?(options = split) source message =
  rejects ~bare:true ~options (prelude ^ source) message

let () =
  describe "Flat arguments" @@ fun it ->
  it "should use only flat variables in a flat argument" (fun () ->
      accepts "f : (@flat x : A) → Flat A\nf x = con x";
      rejects "f : (x : A) → Flat A\nf x = con x" unusable;
      rejects "f : (x : A) → Flat A\nf x = con _" "";
      rejects "f : (x : A) → Flat (P x) → Nat\nf x p = zero" unusable;
      accepts "f : (@♭ x : A) → Flat (P x) → Nat\nf x p = zero";
      accepts {|
postulate g : (@♭ f : A → A) → A
f : A → A
f y = g (λ x → x)
|};
      rejects {|
postulate g : (@♭ f : A → A) → A
f : A → A
f y = g (λ x → y)
|}
        unusable);
  it "should search a flat instance among flat variables" (fun () ->
      let use = {|
postulate g : {{@♭ x : A}} → A
|} in
      accepts (use ^ "f : {{@♭ y : A}} → A\nf = g");
      rejects (use ^ "f : {{y : A}} → A\nf = g") "");
  it "should not take a let value for a flat variable" (fun () ->
      rejects "f : (@♭ y : A) → Flat A\nf y = let z = y in con z" unusable);
  it "should check the parameters of an enclosing module" (fun () ->
      accepts
        {|
module _ (@♭ x : A) where
  c : A
  c = x
  f : Flat A
  f = con c
|};
      rejects
        {|
module _ (x : A) where
  c : A
  c = x
  f : Flat A
  f = con c
|}
        "[InvalidModalTelescopeUse]");
  it "should compare the cohesion of function types" (fun () ->
      accepts "f : (@♭ x : A) → Flat A\nf = λ x → con x";
      accepts "f : (@♭ x : A) → Flat A\nf = con";
      rejects "f : (x : A) → Flat A\nf = con" "";
      rejects "f : (x : A) → Flat A\nf = λ (@♭ x) → con x"
        "[WrongCohesionInLambda]");
  it "should match on a flat argument only under --flat-split" (fun () ->
      let first = "f : (@♭ p : Σ A P) → Flat A\nf (x , y) = con x" in
      accepts first;
      rejects ~options:cohesion first "[SplitOnUnusableCohesion]";
      accepts
        "f : (@♭ n : Nat) → Flat Nat\nf zero = con zero\nf (suc n) = con n";
      rejects "f : (n : Nat) → Flat Nat\nf zero = con zero\nf (suc n) = con n"
        unusable);
  it "should solve a flat variable only by a flat equation" (fun () ->
      rejects "f : (@♭ x y : A) → x ≡ y → Flat (x ≡ y)\nf x .x refl = con refl"
        "is flat, but its equation";
      accepts
        {|
f : (@♭ x y : A) (@♭ p : x ≡ y) → Flat (x ≡ y)
f x .x refl = con refl
|};
      accepts "f : (@♭ x : A) (y : A) → x ≡ y → Flat A\nf x y refl = con y";
      accepts
        {|
data D : (@♭ n : Nat) → Set where
  d : (@♭ n : Nat) → D n
f : (@♭ n : Nat) → D n → Flat Nat
f n (d .n) = con n
|});
  it "should need --cohesion for the attribute" (fun () ->
      Source_cases.rejects ~bare:true ~options:"" "f : @♭ Set → Set₁\nf _ = Set"
        "[AttributeKindNotEnabled]")
