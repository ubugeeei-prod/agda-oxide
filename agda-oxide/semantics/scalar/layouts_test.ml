let assert_eq = Test.assert_eq

let register ~check ~entry ~refuses it =
  it "should distinguish builtin constructors from matching local shapes"
    (fun () ->
      let checked =
        check
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
data Bit : Set where
  off on : Bit
data Count : Set where
  start : Count
  next : Count → Count
|}
      in
      let find = entry checked in
      let bool =
        Scalar.boolean_layout checked (find "Agda.Builtin.Bool.Bool")
      in
      let nat = Scalar.natural_layout checked (find "Agda.Builtin.Nat.Nat") in
      assert_eq
        ~expected:(find "Agda.Builtin.Bool.false", find "Agda.Builtin.Bool.true")
        (bool.false_, bool.true_);
      assert_eq
        ~expected:(find "Agda.Builtin.Nat.zero", find "Agda.Builtin.Nat.suc")
        (nat.zero, nat.suc);
      refuses "entry must return the checked builtin Boolean type" (fun () ->
          ignore (Scalar.boolean_layout checked (find "demo.Bit")));
      refuses "entry must return the checked builtin natural type" (fun () ->
          ignore (Scalar.natural_layout checked (find "demo.Count"))))
