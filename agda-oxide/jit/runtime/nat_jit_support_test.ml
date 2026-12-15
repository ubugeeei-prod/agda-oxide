module Erased = Nat_erased

(* Every program goes through the erased front end (decision 1354). *)
module NatJit = struct
  include Nat_jit

  let front_end = Erased.front_end

  let prepare ?native ?arena checked ~entry =
    prepare ~front_end ?native ?arena checked ~entry

  let object_code ?arena ~max_bytes checked ~entry =
    object_code ~front_end ?arena ~max_bytes checked ~entry

  let dump ?arena ~max_bytes checked ~entry =
    dump ~front_end ?arena ~max_bytes checked ~entry
end

let check body =
  let source =
    Source.of_string
      ("module sample where\nimport Agda.Builtin.Nat as N\n" ^ body)
  in
  match Check.run ~path:"sample.agda" source with
  | Ok checked -> checked
  | Error diagnostic -> Test.fail diagnostic.message

let prepare native body =
  let checked = check body in
  NatJit.prepare ~native checked ~entry:(Check.Hir.global_count checked - 1)

let main expr = "main : N.Nat → N.Nat\nmain x = " ^ expr ^ "\n"

let both body action =
  List.iter
    (fun native -> action (Result.get_ok (prepare native body)))
    [ false; true ]

let count =
  "count : N.Nat → N.Nat\ncount N.zero = 0\ncount (N.suc k) = N.suc (count k)\n"

let exhausted = Error (Scalar.Limit "natural recursion budget exhausted")
