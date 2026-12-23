let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should fill a hidden argument of an empty type with the binder" (fun () ->
      accepts ~bare:true
        {|data ⊥ : Set where
data ⊤ : Set where
  tt : ⊤
Family : ⊥ → Set
Family ()
evidence : {x : ⊥} → Family x
evidence {()}
use : ({x : ⊥} → Family x) → ⊤
use _ = tt
test : ⊤
test = use evidence
|});
  it "should leave a hidden argument of an inhabited type open" (fun () ->
      rejects ~bare:true
        {|open import Agda.Builtin.Nat using (Nat)
data ⊤ : Set where
  tt : ⊤
constant : {x : Nat} → ⊤
constant = tt
use : {A : Set} → ({x : Nat} → A) → Nat
use _ = 0
test : Nat
test = use constant
|}
        "unsolved metavariable")
