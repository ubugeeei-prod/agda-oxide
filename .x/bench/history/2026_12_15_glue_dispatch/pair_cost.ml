module Opening = Eval_jit.Glue_opening

type mode = Ordinary | Left | Both

let () =
  let mode =
    match Sys.argv.(1) with
    | "ordinary" -> Ordinary
    | "left" -> Left
    | "both" -> Both
    | _ -> invalid_arg "expected ordinary, left or both"
  in
  let turns = int_of_string Sys.argv.(2) in
  if turns < 1 || turns > 4096 || 262144 mod turns <> 0 then
    invalid_arg "group size must divide 262144 and be in 1..4096";
  let before = Gc.allocated_bytes () in
  let st, left, opened, _, _, _ = Glue_fixture_test.opening ~n:12 () in
  let base = Term.App (Glue_fixture_test.lam (Term.Var 1), Term.Var 0) in
  let right, _, _ =
    Glue_fixture_test.direct_right st opened ~slot:12 ~base ()
  in
  let checksum = ref 0 in
  let read_face = function
    | Term.VDef (id, [ _; _; Term.EApp face; _; _; _ ]) ->
        checksum := !checksum + id + Hashtbl.hash (Eval.force_operand st face)
    | _ -> failwith "expected a Glue face"
  in
  for _ = 1 to 262144 / turns do
    let plan = ref Null in
    for i = 1 to turns do
      let fresh = Term.VRigid (i, []) in
      let y =
        match !plan with
        | This p when mode = Both -> (
            match Opening.open_right p st ~fresh ~right with
            | This value -> value
            | Null -> failwith "missed right")
        | _ -> Eval.instantiate st right fresh
      in
      let x =
        match !plan with
        | This p -> (
            match Opening.run p st ~fresh ~left ~right:y with
            | This value -> value
            | Null -> failwith "missed left")
        | Null ->
            let x = Eval.instantiate st left fresh in
            (if mode <> Ordinary then
               match Opening.observe st ~left ~opened:x ~right:y with
               | This p -> plan := This p
               | Null -> failwith "missed observation");
            x
      in
      read_face x;
      read_face y
    done
  done;
  let allocated = Gc.allocated_bytes () -. before in
  Printf.printf "%d %d %d\n" !checksum st.fuel st.depth;
  Printf.eprintf "allocated %.0f\n" allocated
