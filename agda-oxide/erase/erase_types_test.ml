module Support = Erase_support_test

let describe = Test.describe
let assert_eq, fail = Test.(assert_eq, fail)

let run () =
  describe "declaration types" @@ fun it ->
  let lower, header = Support.(lower, header) in
  it "should describe generic exports, aliases and the datatypes they name"
    (fun () ->
      let program =
        lower
          (header
         ^ "data Pair (A B : Set) : Set where\n\
           \  pair : A → B → Pair A B\n\
            Twice : Set → Set\n\
            Twice A = Pair A A\n\
            double : {A : Set} → A → Twice A\n\
            double x = pair x x\n")
      in
      match (Erase.exports program, Erase.datatypes program) with
      | [ double ], [ pair ] ->
          let a = Erase.Ty_variable "A" and b = Erase.Ty_variable "B" in
          assert_eq ~expected:[ "A" ] double.generic;
          assert_eq
            ~expected:
              (Erase.Ty_function ([ a ], Erase.Ty_data (pair.data_id, [ a; a ])))
            double.ty;
          assert_eq ~expected:[ "A"; "B" ] pair.generics;
          assert_eq
            ~expected:[ [ a; b ] ]
            (List.map (fun (_, _, fields) -> fields) pair.constructors)
      | _ -> fail "expected one export and one datatype")
