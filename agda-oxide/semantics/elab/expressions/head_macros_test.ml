let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Reflection using (Term; TC; unify; con; bindTC)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
macro
  solve : Term → TC ⊤
  solve hole = unify hole (con (quote refl) [])
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
|}

let register it =
  it "should run a proof macro as the operand of a map" (fun () ->
      accepts ~bare:true
        (shared ^ "test : (n : Nat) → suc n ≡ suc n\ntest n = cong suc solve\n"));
  it "should refuse a proof that the operand's goal does not admit" (fun () ->
      rejects ~bare:true
        (shared
       ^ "test : (m n : Nat) → suc m ≡ suc n\ntest m n = cong suc solve\n")
        "m !=< m ≡ n")
