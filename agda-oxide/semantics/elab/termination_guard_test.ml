let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination guards" @@ fun it ->
  it "should preserve a guard through ordinary mutually recursive paths"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source last =
        {|
open import Agda.Builtin.Cubical.Path
data Step (A : Set) : Set where
  zero : Step A
  suc : A → Step A
record N : Set where
  coinductive
  field force : Step N
open N
∞ : N
force ∞ = suc ∞
p : N → ∞ ≡ ∞
q : Step N → suc ∞ ≡ suc ∞
force (p n i) = q (force n) i
q zero = λ _ → suc ∞
|}
        ^ last ^ "\n"
      in
      accepts ~bare:true ~options (source "q (suc n) = λ i → suc (p n i)");
      accepts ~bare:true ~options (source "q (suc n) i = suc (p n i)");
      rejects ~bare:true ~options
        (source "q (suc n) = λ i → force (p n i)")
        "termination checking failed");
  it "should follow a recursive field through a defined type family" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source body =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
record R : Set
data D : Set
F : Bool → Set
F true = R
F false = Bool
record R where
  coinductive
  field out : D
data D where
  wrap : (b : Bool) → F b → D
open R
f : R
g : D
out f = g
g = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true ~options (source "wrap true f");
      rejects ~bare:true ~options (source "out f") "termination checking failed");
  it "should require structural descent after an interval pattern" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source base step =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
module _ {A : Set} where
  pass : (Nat → A) → Nat → A
  pass f = f
  law : (λ (x : _ → A) → pass x) ≡ (λ x → x)
  law i f zero = |}
        ^ base ^ "\n  law i f (suc n) = " ^ step ^ "\n"
      in
      let step = "law i (λ k → f (suc k)) n" in
      accepts ~bare:true ~options (source "f zero" step);
      rejects ~bare:true ~options
        (source "f zero" "law i f (suc n)")
        "termination checking failed";
      rejects ~bare:true ~options
        (source "f (suc zero)" step)
        "at the endpoint i0");
  it "should ignore dotted higher constructors but keep ordinary descent"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let family =
        {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
data N : Set where
  start : N
  next : N → N
  step : (x : N) → Path (next x) x
data Seen : N → Set where
  seen : (x : N) → Seen (next x)
|}
      in
      accepts ~options
        (family
       ^ {|
count : ℕ → (x : N) → Seen x → ℕ
count zero x p = zero
count (suc n) .(next x) (seen x) = count n (next x) (seen x)
|}
        );
      rejects ~options
        (family
       ^ {|
loop : (all : (x : N) → Seen x) → (x : N) → Seen x → ℕ
loop all .(next x) (seen x) = loop all x (all x)
|}
        )
        "termination checking failed for loop")
