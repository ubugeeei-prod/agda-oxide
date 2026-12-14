(* Dune compiles the actual expressions against the current core interfaces. *)
let () =
  let plans =
    Iarray.map
      (fun case ->
        let _, _, p = Eval_jit_fixture_test.make case in
        p)
      Eval_jit_fixture_test.cases
  in
  print_endline
    "let single : (Term.t -> Term.operand list -> Term.term iarray -> \
     Term.value) iarray = [:";
  Iarray.iter (fun p -> Printf.printf "%s;\n" (Eval_jit.emit p)) plans;
  print_endline ":]";
  Printf.printf "let batch : Eval_jit.Batch.code iarray = %s\n"
    (Option.get (Eval_jit.Batch.emit plans));
  let edges =
    Iarray.map
      (fun (_, nested, capture) ->
        let _, _, _, _, version =
          Eval_jit_fixture_test.make_edge ~nested ~capture
        in
        version)
      Eval_jit_fixture_test.edge_cases
  in
  Printf.printf "let edges : Eval_jit.Batch.code iarray = %s\n"
    (Option.get (Eval_jit.Batch.emit edges))
