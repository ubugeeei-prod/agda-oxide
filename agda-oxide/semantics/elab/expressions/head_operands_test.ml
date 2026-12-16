let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head operands" @@ fun it ->
  it "should infer a lambda domain from the operand that follows it" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero)

data Box (A : Set) : Set where
  box : A → Box A

apply : {A B : Set} → (A → B) → Box A → B
apply f (box x) = f x

run : Box ({n : Nat} → Nat → Nat) → %s
run f = apply (λ g → g {zero} zero) f
|}
          result
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "!=<");
  it "should check the proof argument before inferring a partial map" (fun () ->
      let source family result last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

_$_ : {A : Set} {B : %s} → ((x : A) → %s) → (x : A) → %s
f $ x = f x

cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

data Tag : Nat → Nat → Nat → Set where
Env : Set
Env = {i : Nat} → (a b : Nat) → Tag i a b

law : {g h : Env} → _≡_ {A = Env} g h → g {zero} zero zero ≡ h {zero} zero zero
law p = cong (λ f → f _ %s) $ p
|}
          family result result last
      in
      let check family result =
        accepts ~bare:true (source family result "_");
        rejects ~bare:true (source family result "(suc zero)") "!=<"
      in
      check "A → Set" "B x";
      check "Set" "B")
