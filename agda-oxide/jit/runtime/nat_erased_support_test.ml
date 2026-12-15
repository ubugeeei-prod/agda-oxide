module NatJit = Nat_jit
module Erased = Nat_erased

let assert_eq, require, fail = Test.(assert_eq, require, fail)

let check body =
  let source =
    Source.of_string
      ("module sample where\n\
        import Agda.Builtin.Nat as N\n\
        open import Agda.Builtin.Bool using (Bool; true; false)\n" ^ body)
  in
  match Check.run ~path:"sample.agda" source with
  | Ok checked -> (checked, Check.Hir.global_count checked - 1)
  | Error diagnostic -> fail diagnostic.message

let front_end = Erased.front_end

let prepare ?arena native body =
  let checked, entry = check body in
  NatJit.prepare ~front_end ~native ?arena checked ~entry

(* Run the plan in both evaluators. *)
let show = function
  | Ok n -> string_of_int n
  | Error
      ( Scalar.Unsupported_entry reason
      | Scalar.Limit reason
      | Scalar.Backend_error reason ) ->
      reason

let agree ?arena body inputs expected =
  let checked, entry = check body in
  List.iter
    (fun native ->
      let erased =
        match NatJit.prepare ~front_end ~native ?arena checked ~entry with
        | Ok code -> code
        | Error error ->
            fail
              (match error with
              | Scalar.Unsupported_entry reason
              | Limit reason
              | Backend_error reason ->
                  reason)
      in
      List.iter2
        (fun input expected ->
          assert_eq ~show ~expected (NatJit.call erased input))
        inputs expected)
    [ false; true ]

let refused body fragment =
  match prepare true body with
  | Ok _ -> fail "expected a refusal"
  | Error (Scalar.Unsupported_entry reason) ->
      require (Test.contains reason fragment) reason
  | Error _ -> fail "expected an unsupported entry"

let main expr = "main : N.Nat → N.Nat\nmain x = " ^ expr ^ "\n"
let exhausted = Error (Scalar.Limit "natural recursion budget exhausted")
