let raises = Test.raises
let cells values = List.map (fun value -> { Term.operand_raw = value }) values
let variable level = Term.VRigid (level, [])
let set_value = Term.VSort (Term.VUniverse Term.zero_level)

(* A spine is kept with the last argument first. *)
let spine arguments =
  List.rev_map
    (fun argument -> Term.EApp { Term.operand_raw = argument })
    arguments

let escapes rename =
  raises ~expected:"Exit"
    ~matches:(function Exit -> true | _ -> false)
    (fun () -> ignore (rename () : Term.term))

let mismatch rename =
  raises ~expected:"Term.Mismatch"
    ~matches:(function Term.Mismatch -> true | _ -> false)
    (fun () -> ignore (rename () : Term.term))
