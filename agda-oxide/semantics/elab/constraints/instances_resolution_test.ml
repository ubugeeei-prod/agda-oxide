let accepts, rejects = Source_cases.(accepts, rejects)

let numbers =
  {|
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }
|}

let register it =
  it "should resolve a numeral instance before projecting its indexed result"
    (fun () ->
      let source ?(other = "") instance_ n =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.FromNat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
|}
        ^ instance_
        ^ {|
Family : Nat → Set
Family zero = Σ Nat (λ _ → Nat → Nat)
Family (suc n) = Nat
value : (n : Nat) → Family n
value zero = zero , suc
value (suc n) = n
|}
        ^ other ^ "\ntest : Nat\ntest = value " ^ n ^ " .snd zero\n"
      in
      let other = {|
record Other : Set where
  field snd : Nat
open Other
|} in
      let shifted =
        {|
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → suc n }
|}
      in
      accepts ~bare:true (source numbers "0");
      accepts ~bare:true (source ~other numbers "0");
      rejects ~bare:true (source numbers "1") "snd is not a field of Nat";
      rejects ~bare:true (source shifted "0") "snd is not a field of Nat";
      rejects ~bare:true (source "" "0") "No instance of type");
  it "should use the common index after a generalized projection" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Primitive using (Level; lsuc)
record View (a : Level) : Set (lsuc a) where
  field El : Set a → Set a
open View ⦃ ... ⦄
data Box {a} (X : Set a) : Set a where
  box : X → Box X
Fn : Bool → Set → Set
Fn true X = X → Bool
Fn false X = Bool
record Act {a} (b : Bool) (F : Set a) (X : Set) : Set a where
  field _#_ : F → Fn b X
open Act ⦃ ... ⦄
instance
  view : ∀ {a} → View a
  view .El X = Box X
  first : ∀ {a} {X : Set a} → Act true (Box X) Bool
  first ._#_ _ y = y
  second : ∀ {a} {X : Set a} → Act true (Box X) Nat
  second ._#_ _ y = false
private variable
  a : Level
postulate
  P : Bool → Set
  law : {X : Set a} (f : El X) → P (f # |}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "true");
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "X") "No instance of type Act")
