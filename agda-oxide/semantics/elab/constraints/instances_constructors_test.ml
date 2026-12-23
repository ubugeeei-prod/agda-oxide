let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should count written arguments before accepting a function instance"
    (fun () ->
      let source carrier =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_)
data Exp : Set where
  v : Nat → Exp
data Ne : Set where
  v : Nat → Ne
record Monotone (A B : Set) : Set where
  field _[_] : A → B → A
open Monotone {{...}}
postulate
  instance
    obj : Monotone Exp Nat
    fn : Monotone |}
        ^ carrier ^ {| Nat
  test : v zero [ zero ] ≡ v zero
|}
      in
      accepts ~bare:true (source "(Nat → Exp)");
      rejects ~bare:true (source "Ne") "candidates obj, fn");
  it "should compare the result of a partially applied constructor in trials"
    (fun () ->
      let source other =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Exp : Set where
  v : Nat → Exp
data Ne : Set where
  v : Nat → Ne
record Ops (A : Set) : Set where
  field
    q : A → A
    id : A
open Ops {{...}}
instance
  ops : Ops (Nat → Exp)
  Ops.q ops x = x
  Ops.id ops = v
|}
        ^ other
        ^ {|
_≗_ : {A B : Set} → (A → B) → (A → B) → Set
f ≗ g = ∀ x → f x ≡ g x
test : q v ≗ id
test zero = refl
test (suc _) = refl
|}
      in
      accepts ~bare:true
        (source
           {|
  nat : Ops (Nat → Nat)
  Ops.q nat x = x
  Ops.id nat x = x
|});
      rejects ~bare:true
        (source
           {|
  neutral : Ops (Nat → Ne)
  Ops.q neutral x = x
  Ops.id neutral = v
|})
        "cannot match on a value of type")
