let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should refuse a name that reads as itself and as a part" (fun () ->
      let source term =
        {|module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
postulate
  _+_ : Nat → Nat → Nat
  f : Nat → Nat
  g : (Nat → Nat) → Nat
  ! : Nat
  _! : Nat → Nat
test : Nat
test = |}
        ^ term ^ "\n"
      in
      accepts ~bare:true (source "zero + zero");
      rejects ~bare:true (source "f !") "can be read either way";
      accepts ~bare:true (source "g (_+ zero)");
      rejects ~bare:true (source "+ zero") "could not parse");
  it "should refuse a part whose operators have different fixities" (fun () ->
      let source expression =
        {|module test where
open import Agda.Builtin.Nat using (Nat)
module A where
  infixl 5 _⊕_
  postulate _⊕_ : Nat → Nat → Nat
module B where
  infixr 4 _⊕_
  postulate _⊕_ : Nat → Nat → Set
open A
open B
test : Nat
test = |}
        ^ expression ^ "\n"
      in
      accepts ~bare:true (source "0");
      rejects ~bare:true (source "0 ⊕ 1")
        "belongs to declarations with different precedence levels")
