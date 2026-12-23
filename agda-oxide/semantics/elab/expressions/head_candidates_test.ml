let accepts, rejects = Source_cases.(accepts, rejects)

(* Two datatypes share both constructor names, and an instance shows which
   one an application builds. *)
let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
data Left : Set where
  leaf : Nat → Left
  node : Left → Left
data Right : Set where
  leaf : Bool → Right
  node : Right → Right
record Side (A : Set) : Set where
  field side : Nat
open Side
instance
  left : Side Left
  left .side = 0
  right : Side Right
  right .side = 1
of-value : {A : Set} → A → ⦃ Side A ⦄ → Nat
of-value _ ⦃ s ⦄ = side s
|}

let register it =
  it "should choose a constructor by the type of a named operand" (fun () ->
      let source type_ expected =
        shared ^ "test : (x : " ^ type_ ^ ") → of-value (leaf x) ≡ " ^ expected
        ^ "\ntest x = refl\n"
      in
      accepts ~bare:true (source "Nat" "0");
      accepts ~bare:true (source "Bool" "1");
      rejects ~bare:true (source "Bool" "0") "1 ≡ 1 !=< 1 ≡ 0");
  it "should look past the hidden arguments of an operand's type" (fun () ->
      accepts ~bare:true
        (shared
       ^ "test : (x : {u : ⊤} → Bool) → of-value (leaf x) ≡ 1\ntest x = refl\n"
        ));
  it "should wait for a let use before checking a constructor's applied operand"
    (fun () ->
      let source input =
        shared ^ "use : " ^ input ^ " → Nat\nuse _ = zero\n"
        ^ "test : (f : Nat → Bool → Nat) → Nat\n"
        ^ "test f = let z = leaf (f zero true) in use z\n"
      in
      accepts ~bare:true (source "Left");
      rejects ~bare:true (source "Right") "Nat !=< Bool";
      rejects ~bare:true (source "{A : Set} → A") "ambiguous constructor");
  it "should leave a name with no fitting operand ambiguous" (fun () ->
      rejects ~bare:true
        (shared
       ^ "postulate use : {A : Set} → A → Nat\n\
          test : (x : Left) → Nat\n\
          test x = use (leaf x)\n")
        "ambiguous constructor")
