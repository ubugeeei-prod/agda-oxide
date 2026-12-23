let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
data Maybe (A : Set) : Set where
  none : Maybe A
  some : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
none >>= f = none
some x >>= f = f x
_>>_ : {A B : Set} → Maybe A → Maybe B → Maybe B
m >> n = m >>= λ _ → n
|}

let register it =
  it "should run the statements of a block in order" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|test : Maybe Nat
test = do
  x ← some 1
  some 5
  let y = x + x
  z ← some (y + x)
  some (z + y)
proof : test ≡ some 5
proof = refl
|}
        ));
  it "should keep an operand of a block together" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|keep : Maybe Nat → Maybe Nat
keep m = m
test : Maybe Nat
test = do
  x ← keep (some 2)
  keep (some x)
proof : test ≡ some 2
proof = refl
|}
        ));
  it "should take a value apart and use the alternatives" (fun () ->
      let source value expected =
        shared
        ^ {|test : Nat → Maybe Nat
test n = do
  suc m ← some n
    where zero → some 7
  some m
|}
        ^ "proof : test " ^ value ^ " ≡ some " ^ expected ^ "\nproof = refl\n"
      in
      accepts ~bare:true (source "4" "3");
      accepts ~bare:true (source "0" "7"));
  it "should need an operator that is in scope" (fun () ->
      rejects ~bare:true
        {|open import Agda.Builtin.Nat using (Nat)
test : Nat → Nat
test n = do
  m ← n
  m
|}
        "_>>=_")
