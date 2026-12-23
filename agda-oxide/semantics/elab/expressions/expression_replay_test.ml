let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
data Left : Set where
  one : Nat → Left
data Right : Set where
  one : Bool → Right
record Box (A : Set) : Set where
  field value : A
record Crate (A : Set) : Set where
  field value : A
first : {A : Set} → A → A → A
first x _ = x
|}

let register it =
  it "should read a waiting constructor in the scope where it is written"
    (fun () ->
      let source value =
        shared ^ "test : (r : Right) → Right\ntest r = let inner = " ^ value
        ^ " in first (one inner) r\n"
      in
      accepts ~bare:true (source "true");
      rejects ~bare:true (source "0") "Right !=< Left");
  it "should build the record that a later operand determines" (fun () ->
      let source value =
        shared
        ^ "test : (c : Crate Nat) → Crate Nat\n\
           test c = first (record { value = " ^ value ^ " }) c\n"
      in
      accepts ~bare:true (source "1");
      rejects ~bare:true (source "true") "Bool !=< Nat");
  it "should check a waiting lambda with the type its result settles" (fun () ->
      let source result =
        shared
        ^ "apply : {A B : Set} → (A → B) → A → B\n\
           apply f x = f x\n\
           test : apply (λ { zero → true ; (suc n) → false }) 2 ≡ " ^ result
        ^ "\ntest = refl\n"
      in
      accepts ~bare:true (source "false");
      rejects ~bare:true (source "true") "false ≡ false !=< false ≡ true")
