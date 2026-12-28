module Erased = Nat_erased

(* Every program goes through the erased front end (decision 1354). *)
module NatJit = struct
  include Nat_jit

  let front_end = Erased.front_end

  let prepare ?native ?arena checked ~entry =
    prepare ~front_end ?native ?arena checked ~entry
end

let check, main = Unary_programs_test.(check, main)

let prepare native body =
  let checked = check body in
  NatJit.prepare ~native checked ~entry:(Check.Hir.global_count checked - 1)

let both body action =
  List.iter
    (fun native -> action (Result.get_ok (prepare native body)))
    [ false; true ]

let count =
  "count : N.Nat → N.Nat\ncount N.zero = 0\ncount (N.suc k) = N.suc (count k)\n"

let exhausted = Error (Scalar.Limit "natural recursion budget exhausted")
