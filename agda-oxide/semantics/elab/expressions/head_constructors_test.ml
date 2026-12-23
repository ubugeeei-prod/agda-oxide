let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
data Left : Set where
  one : Nat → Left
  both : Nat → Nat → Left
data Right : Set where
  one : Bool → Right
  both : Bool → Bool → Right
second : {A : Set} → A → A → A
second _ y = y
|}

let register it =
  it "should choose the candidate that the expected datatype has" (fun () ->
      accepts ~bare:true (shared ^ "test : Left\ntest = one 0\n");
      accepts ~bare:true (shared ^ "test : Right\ntest = one true\n");
      rejects ~bare:true (shared ^ "test : Right\ntest = one 0\n") "Bool";
      rejects ~bare:true
        (shared ^ "test : Nat\ntest = one 0\n")
        "no constructor of this name builds Nat");
  it "should wait for a later operand to determine the datatype" (fun () ->
      let source last =
        shared ^ "test : (r : Right) → Right\ntest r = second (one " ^ last
        ^ ") r\n"
      in
      accepts ~bare:true (source "true");
      rejects ~bare:true (source "0") "Bool");
  it "should compare the result before checking a function by clauses"
    (fun () ->
      accepts ~bare:true
        {|open import Agda.Builtin.Nat using (Nat; zero; suc)
data Vec : Nat → Set where
  [] : Vec zero
  _∷_ : {n : Nat} → Nat → Vec n → Vec (suc n)
data All (P : Nat → Set) : {n : Nat} → Vec n → Set where
  [] : All P []
  _∷_ : {n x : Nat} {xs : Vec n} → P x → All P xs → All P (x ∷ xs)
data Positive : Nat → Set where
  positive : {n : Nat} → Positive (suc n)
data ⊥ : Set where
test : All (λ n → Positive n → ⊥) (0 ∷ [])
test = (λ { () }) ∷ []
|})
