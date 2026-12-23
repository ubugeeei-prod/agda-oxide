let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
to : {A B : Set} → (A → B) → A → B
to f x = f x
to-hidden : {A B : Set} → ({x : A} → B) → A → B
to-hidden f x = f {x}
to-second : {A B : Set} → (Nat → A → B) → A → B
to-second f x = f 0 x
|}

let register it =
  it "should learn what a clause splits from a later operand" (fun () ->
      let source operand =
        shared ^ "test : to (λ { zero → true ; (suc _) → false }) " ^ operand
        ^ " ≡ true\ntest = refl\n"
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "true") "no clause covers (false)");
  it "should learn what a hidden pattern splits" (fun () ->
      accepts ~bare:true
        (shared
       ^ "test : to-hidden (λ { {true} → 1 ; {false} → 2 }) false ≡ 2\n\
          test = refl\n"));
  it "should learn what is split after a variable" (fun () ->
      accepts ~bare:true
        (shared
       ^ "test : to-second (λ { n true → n ; n false → suc n }) false ≡ 1\n\
          test = refl\n"));
  it "should check clauses that only bind variables" (fun () ->
      accepts ~bare:true
        (shared ^ "test : to (λ { x → x }) 3 ≡ 3\ntest = refl\n"))
