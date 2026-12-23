let accepts, rejects = Source_cases.(accepts, rejects)

let pair =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
record Pair : Set where
  field
    left : Nat
    right : Bool
module Lefts where
  left : Nat
  left = 1
module Both where
  left : Nat
  left = 2
  right : Bool
  right = true
|}

let register it =
  it "should prefer a written field to one of a module" (fun () ->
      let source fields =
        "open import Agda.Builtin.Equality using (_≡_; refl)\n" ^ pair
        ^ "p : Pair\np = record { " ^ fields
        ^ " }\ncheck : Pair.left p ≡ 2\ncheck = refl\n"
      in
      accepts ~bare:true (source "Both");
      accepts ~bare:true (source "left = 2 ; right = true");
      accepts ~bare:true (source "Lefts ; left = 2 ; right = true");
      rejects ~bare:true (source "Both ; left = 3") "3 ≡ 3 !=< 3 ≡ 2");
  it "should refuse a field that two modules give" (fun () ->
      rejects ~bare:true
        (pair ^ "p : Pair\np = record { Lefts ; Both }\n")
        "ambiguous record field from modules: left");
  it "should name a type that is no record" (fun () ->
      rejects ~bare:true
        (pair ^ "p : Nat\np = record { left = 1 }\n")
        "Nat is not a record type";
      rejects ~bare:true
        (pair ^ "p : Nat → Nat\np = record { left = 1 }\n")
        "is not a record type");
  it "should refuse a record that is abstract or erased here" (fun () ->
      rejects ~bare:true
        {|open import Agda.Builtin.Nat using (Nat)
abstract
  record Hidden : Set where
    field value : Nat
h : Hidden
h = record { value = 1 }
|}
        "Constructor of Hidden is abstract, thus, not in scope here")
