let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a private instance available to later siblings only"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
read : ⦃ Nat ⦄ → Nat
read ⦃ x ⦄ = x
module Parent where
  instance
    private
      n : Nat
      n = zero
    proof : read ≡ zero
    proof = refl
law : zero ≡ zero
law = Parent.proof
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "bad : Nat\nbad = Parent.n\n")
        "not in scope: Parent.n";
      rejects ~bare:true
        (source ^ "bad : Nat\nbad = read\n")
        "No instance of type Nat");
  it "should retry a bind payload before collecting local instance fields"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source result =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
record Wrap : Set₁ where
  constructor wrap
  field T : Set → Set
Fn : Bool → Set → Set → Set
Fn true X Y = X → Y
Fn false X Y = Y
record Act (b : Bool) (G X Y : Set) : Set where
  field _#_ : G → Fn b X Y
open Act ⦃ ... ⦄
instance
  app : {X Y : Set} → Act true (X → Y) X Y
  app .Act._#_ f x = f x
record Bind (w : Wrap) : Set₁ where
  field _>>=_ : {A B : Set} → Wrap.T w A → (A → Wrap.T w B) → Wrap.T w B
open Bind ⦃ ... ⦄
data Box (X : Set) : Set where
  box : X → Box X
instance
  second : Bind (wrap (λ A → Bool))
  second .Bind._>>=_ b f = b
  bind : Bind (wrap Box)
  bind .Bind._>>=_ (box x) f = f x
test : Box |}
        ^ result ^ {|
test = do
  x ← box zero
  box # x
|}
      in
      accepts ~bare:true ~options (source "Nat");
      rejects ~bare:true ~options (source "Bool") "No instance of type Act");
  it "should use a shared binder index while the effect projection waits"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source one other =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
record Wrap : Set₁ where
  constructor wrap
  field T : Set → Set
record F (w : Wrap) : Set₁ where
  field pure : {A : Set} → A → Wrap.T w A
open F ⦃ ... ⦄
instance
|}
        ^ one
        ^ {|
  two : F (wrap (λ A → Bool))
  two .F.pure x = true
Fn : Bool → Set → Set → Set
Fn true X Y = X → Y
Fn false X Y = Y
record Act (b : Bool) (G X Y : Set) : Set where
  field _#_ : G → Fn b X Y
open Act ⦃ ... ⦄
instance
  app : {X Y : Set} → Act true (X → Y) X Y
  app .Act._#_ f x = f x
|}
        ^ other ^ {|
test : Nat
test = pure # zero
|}
      in
      let one = {|  one : F (wrap (λ A → A))
  one .F.pure x = x|} in
      let other =
        {|  other : Act true (Bool → Bool) Bool Bool
  other .Act._#_ f x = f x|}
      in
      accepts ~bare:true ~options (source one other);
      rejects ~bare:true ~options (source "" other) "No instance of type F";
      rejects ~bare:true ~options
        (source ""
           {|  other : Act false (Bool → Bool) Bool Bool
  other .Act._#_ f = true|})
        "not a function type");
  it "should compare methods at the common family inferred by candidate trials"
    (fun () ->
      let source operation =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
record Act (A : Nat → Set) (R : Nat → Nat → Set) : Set where
  field act : ∀ {c d} → A d → R c d → A c
open Act {{...}}
postulate S R : Nat → Nat → Set
F : Nat → Bool → Nat → Set
F n false m = R m n
F n true m = S m n
postulate
  other : ∀ {n a b} → S b n → R a b → S a n
  op : ∀ {n a b} → S b n → R a b → S a n
  rel : ∀ {n a b} → R b n → R a b → R a n
run : ∀ {n} i {a b} → F n i b → R a b → F n i a
run false s r = rel s r
run true s r = %s s r
instance
  direct : ∀ {n} → Act (λ m → S m n) R
  direct = record { act = op }
  general : ∀ {n i} → Act (F n i) R
  general {i = i} = record { act = run i }
test : ∀ {n a b} → S b n → R a b → S a n
test s r = act s r
|}
          operation
      in
      accepts ~bare:true (source "op");
      rejects ~bare:true (source "other") "Resolve instance argument")
