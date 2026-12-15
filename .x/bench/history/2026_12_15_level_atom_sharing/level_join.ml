let atom index = Term.VRigid (index, [])

let maximum start count offset =
  Term.VLevel (0, List.init count (fun index -> (atom (start + index), offset)))

let corpus = function
  | "dominated" -> (32, 32, 0, 1, 0, 32)
  | "distinct" -> (32, 1, 32, 0, 0, 33)
  | "singleton" -> (1, 1, 0, 1, 2, 1)
  | _ -> invalid_arg "fixture: dominated, distinct, or singleton"

let () =
  let scenario = Sys.argv.(1) in
  let iterations = int_of_string Sys.argv.(2) in
  let count, added, start, left_offset, right_offset, expected_atoms =
    corpus scenario
  in
  let left = maximum 0 count left_offset in
  let right = maximum start added right_offset in
  let st = Term.create ~max_steps:100_000_000 () in
  let join () = Eval.level_maximum st left right in
  for _ = 1 to 1_000 do
    ignore (Sys.opaque_identity (join ()))
  done;
  Gc.full_major ();
  let fuel = Term.remaining_steps st in
  let bytes = Gc.allocated_bytes () in
  let time = Sys.time () in
  let result = ref left in
  for _ = 1 to iterations do
    result := Sys.opaque_identity (join ())
  done;
  let cpu_ns = (Sys.time () -. time) *. 1e9 in
  let allocated = Gc.allocated_bytes () -. bytes in
  let steps = fuel - Term.remaining_steps st in
  let expected = maximum 0 expected_atoms (max left_offset right_offset) in
  (match !result with
  | Term.VLevel (_, atoms) when List.length atoms = expected_atoms -> ()
  | _ -> failwith "maximum has an unexpected number of atoms");
  let quote = Eval.quote st expected_atoms in
  if not (Term.equal_terms (quote expected) (quote !result)) then
    failwith "maximum changed its quoted result";
  Printf.printf "%s,%d,%.0f,%.0f,%d\n" scenario iterations cpu_ns allocated
    steps
