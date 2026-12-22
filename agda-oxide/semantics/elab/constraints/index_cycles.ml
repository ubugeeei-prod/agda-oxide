(* Decide when an equation between a variable and a term that contains it
   has no solution. *)

(* Whether some constructor of the datatype [data] builds a path. Read the
   target of each constructor, since its path may be named by an alias. *)
let higher_inductive (core : Term.t) data (info : Term.datatype) =
  let builds_path id =
    let constructor = Term.constructor_info core id in
    let rec target level remaining value =
      Term.tick core;
      match Eval.force core value with
      | Term.VPi (_, _, closure) when remaining > 0 ->
          target (level + 1) (remaining - 1)
            (Eval.instantiate core closure (Term.VRigid (level, [])))
      | Term.VDef (head, _) -> remaining > 0 || head <> data
      | _ -> true
    in
    target 0
      (constructor.Term.parameters + constructor.fields)
      (Term.global core id).Term.type_value
  in
  Array.exists builds_path info.constructors

(* A rigid cycle under full inductive constructors has no solution.
   Do not descend into records, stuck calls, projections or metas:
   [n = suc (pred n)] holds at [n = 1]. A path constructor can identify a
   term with one that contains it, so every datatype on the way down must
   have points only. See [Cycles] and [Quotient] in index_cycles.agda. *)
let occurs_strongly_rigid (e : Session.state) slot value =
  let points = Hashtbl.create 4 in
  let inductive data (info : Term.datatype) =
    (not info.record)
    &&
    match Hashtbl.find_opt points data with
    | Some known -> known
    | None ->
        let known = not (higher_inductive e.core data info) in
        Hashtbl.add points data known;
        known
  in
  let under_constructor value =
    match Eval.force e.core value with
    | Term.VCon (id, fields) -> (
        let info = Session.constructor_of e id in
        match Session.datatype_of e info.Term.datatype with
        | Some data
          when List.length fields = info.fields && inductive info.datatype data
          ->
            Some fields
        | _ -> None)
    | _ -> None
  in
  let rec rigid value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VRigid (x, []) -> x = slot
    | value -> (
        match under_constructor value with
        | Some fields -> Eval.exists_value e.core rigid fields
        | None -> false)
  in
  match under_constructor value with
  | Some fields -> Eval.exists_value e.core rigid fields
  | None -> false
