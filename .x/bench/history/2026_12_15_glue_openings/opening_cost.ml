module Opening = Eval_jit.Glue_opening

let () =
  let active =
    match Sys.argv.(1) with
    | "active" -> true
    | "ordinary" -> false
    | _ -> invalid_arg "expected ordinary or active"
  in
  let turns = int_of_string Sys.argv.(2) in
  if turns < 1 || turns > 4096 then invalid_arg "turns outside 1..4096";
  let before = Gc.allocated_bytes () in
  let st, left, right, _, _, _ = Glue_fixture_test.opening ~n:12 () in
  let checksum = ref 0 in
  for _ = 1 to 262144 / turns do
    let plan = ref Null in
    for i = 1 to turns do
      let fresh = Term.VRigid (i, []) in
      let x =
        match !plan with
        | This p -> (
            match Opening.run p st ~fresh ~left ~right with
            | This v -> v
            | Null -> failwith "missing guarded opening")
        | Null ->
            let opened = Eval.instantiate st left fresh in
            (if active then
               match Opening.observe st ~left ~opened ~right with
               | This p -> plan := This p
               | Null -> failwith "missing observation");
            opened
      in
      match x with
      | Term.VDef (id, [ _; _; Term.EApp face; _; _; _ ]) ->
          checksum := !checksum + id + Hashtbl.hash (Eval.force_operand st face)
      | _ -> failwith "expected an interior Glue type"
    done
  done;
  let allocated = Gc.allocated_bytes () -. before in
  Printf.printf "%d %d %d\n" !checksum st.fuel st.depth;
  Printf.eprintf "allocated %.0f\n" allocated
