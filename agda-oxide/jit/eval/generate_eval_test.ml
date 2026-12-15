module Jit = Eval_jit
module Fixture = Eval_jit_fixture_test

(* Dune compiles the actual expressions against the current core interfaces. *)
let () =
  let plans =
    Iarray.map
      (fun case ->
        let _, _, p = Fixture.make case in
        p)
      Fixture.cases
  in
  print_endline
    "let single : (Term.t -> Term.operand list -> Term.term iarray -> \
     Term.value) iarray = [:";
  Iarray.iter (fun p -> Printf.printf "%s;\n" (Jit.emit p)) plans;
  print_endline ":]";
  Printf.printf "let batch : Eval_jit.Batch.code iarray = %s\n"
    (Option.get (Jit.Batch.emit plans));
  let edges =
    Iarray.map
      (fun (_, nested, capture) ->
        let _, _, _, _, version = Fixture.make_edge ~nested ~capture in
        version)
      Fixture.edge_cases
  in
  Printf.printf "let edges : Eval_jit.Batch.code iarray = %s\n"
    (Option.get (Jit.Batch.emit edges))
