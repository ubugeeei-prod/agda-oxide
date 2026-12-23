let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should wait for a forward declaration before choosing a constructor"
    (fun () ->
      (* While [test] is stuck, the motive decides between the constructors
         on both sides of the equation. *)
      let source clauses =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
data P : Set where
  con : Nat → P
data Q : Set where
  con : Nat → Q
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
case : {A : Set} (x : A) (B : A → Set) → ((y : A) → B y) → B x
case x B f = f x
record Box (A : Set) : Set where
  constructor box
  field get : A
test : Nat → Nat → Bool
ok : ∀ {x y : Nat} → x ≡ y → Box (_≡_ {A = P} (con x) (con y))
ok {x} {y} eq = case (test x y) (λ _ → Box (con x ≡ con y)) λ where
  true → box (cong con eq)
  false → box (cong con eq)
|}
        ^ clauses
      in
      accepts ~bare:true
        (source "test Nat.zero _ = false\ntest (Nat.suc _) _ = true\n");
      rejects ~bare:true (source "test _ _ = false\n") "ambiguous constructor")
