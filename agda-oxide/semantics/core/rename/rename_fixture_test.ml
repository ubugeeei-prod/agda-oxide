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

let pair st =
  let add name definition =
    let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
    Term.add_global st ~name ~type_ ~type_value:set_value definition
  in
  let first = add "fst" Term.Axiom and second = add "snd" Term.Axiom in
  let record =
    {
      Term.parameters = 0;
      indices = 0;
      constructors = [||];
      record = true;
      eta = true;
      projections = [| first; second |];
      transport_parameters = [||];
      irrelevant = [| false; false |];
      positive = [||];
      defined = true;
    }
  in
  let datatype = add "Pair" (Term.Datatype record) in
  let constructor =
    add "pair"
      (Term.Constructor
         {
           datatype;
           ordinal = 0;
           parameters = 0;
           fields = 2;
           index_fields = None;
         })
  in
  record.constructors <- [| constructor |];
  (record, constructor, first, second)
