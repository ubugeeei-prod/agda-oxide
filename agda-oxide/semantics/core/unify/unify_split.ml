module Spines = Unify_spines

(* Agda maps a split on a higher inductive type over composition.
   Require the last argument to be the scrutinee, with no refinement
   of indices, and the motive to be constant in that argument. *)
let split_target st level entry prefix source base =
  let arity = List.length prefix in
  let rec split n = function
    | Term.Bind rest when n > 0 ->
        Term.tick st;
        split (n - 1) rest
    | Term.Bind (Term.Split { slot; data; branches; index_refinements = None })
      when n = 0 && data = source && slot = arity ->
        branches
    | _ -> raise Term.Mismatch
  in
  (match (entry.Term.definition, (Term.global st source).Term.definition) with
  | ( Term.Function { Term.tree = Some tree; _ },
      Term.Datatype
        {
          Term.defined = true;
          Term.record = false;
          Term.indices = 0;
          Term.constructors;
          _;
        } )
    when not (entry.sealed || (Term.global st source).Term.sealed) ->
      let branches = split arity tree in
      if not (Eval.SplitCompositions.has_path_branch st constructors branches 0)
      then raise Term.Mismatch
  | _ -> raise Term.Mismatch);
  match Spines.applied_type st entry prefix with
  | Term.VPi (_, domain, body)
    when (match Eval.force st domain with
         | Term.VDef (data, _) -> data = source
         | _ -> false)
         && ((not (Term.free_in 0 body.body))
            || not
                 (Eval.mentions_parent st level
                    (Eval.instantiate st body (Term.VRigid (level, []))))) ->
      Eval.force st (Eval.instantiate st body base)
  | _ -> raise Term.Mismatch

let map_sides st map sides =
  let ( <@> ) = Eval.Build.( <@> ) in
  let builder = Eval.Build.create () in
  let f = Eval.Build.capture builder map in
  let u = Eval.Build.capture builder sides in
  let term =
    Eval.Build.lambda "i"
      (fun i ->
        Eval.Build.lambda ~irrelevant:true "o" (fun o -> f <@> (u <@> i <@> o)))
      0
  in
  Eval.eval st (Eval.Build.environment builder) term

(* The names shared by the composition [comp] and the transport. *)
let composition_names st comp transport =
  match
    ( (Term.global st comp).Term.definition,
      (Term.global st transport).Term.definition )
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
      Term.Primitive (Term.Kan (Term.Transport, other)) )
    when names = other ->
      names
  | _ -> raise Term.Mismatch

(* The datatype, face, sides and base of a composition. *)
let composed_argument st comp argument =
  match Eval.observed st (Eval.force st argument) with
  | Term.VDef
      ( op,
        [
          Term.EApp base; Term.EApp sides; Term.EApp face; Term.EApp carrier; _;
        ] )
    when op = comp ->
      let source =
        match Eval.force st (Eval.force_operand st carrier) with
        | Term.VDef (id, _) -> id
        | _ -> raise Term.Mismatch
      in
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let face = Eval.force_operand st face in
      (source, face, sides, base)
  | _ -> raise Term.Mismatch

(* The universe level of an eta record or a nonindexed datatype. *)
let data_level st = function
  | Term.VDef (id, args)
    when (not (Term.global st id).Term.sealed)
         && (Term.eta_record st id
            ||
            match (Term.global st id).Term.definition with
            | Term.Datatype
                {
                  Term.defined = true;
                  Term.indices = 0;
                  Term.record = false;
                  _;
                } ->
                true
            | _ -> false) -> (
      match Spines.applied_type st (Term.global st id) args with
      | Term.VSort (Term.VUniverse u) -> u
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

let constant_line value =
  Term.VLam
    ( Term.explicit "i",
      { Term.env = [ { Term.operand_raw = value } ]; Term.body = Term.Var 1 } )

(* For a constant motive Agda maps the split over the sides and
   base using primComp. For an eta record or a nonindexed datatype,
   reconstruct that clause only against its expanded hcomp. The
   transport of a point constructor can already have reduced. *)
let composition st level fn prefix arg comp transport =
  let entry = Term.global st fn in
  let names = composition_names st comp transport in
  (* A function-valued split may be applied to a point after composition.
     Keep that application outside comp so transport still sees it. *)
  let arg, prefix, rest =
    match (Eval.force st arg, prefix) with
    | Term.VCon _, Term.EApp x :: xs -> (Eval.force_operand st x, xs, [ arg ])
    | _ -> (arg, prefix, [])
  in
  let source, face, sides, base = composed_argument st comp arg in
  let target = split_target st level entry prefix source base in
  let universe =
    match (target, rest) with
    | Term.VPi ({ visibility = Term.Explicit; _ }, dom, body), [ x ]
      when not (Term.free_in 0 body.body) ->
        Eval.level_maximum st
          (data_level st (Eval.force st dom))
          (data_level st (Eval.force st (Eval.instantiate st body x)))
    | _, [] -> data_level st target
    | _ -> raise Term.Mismatch
  in
  let map = Term.VDef (fn, prefix) in
  let mapped = map_sides st map sides in
  let result =
    match
      Eval.heterogeneous_composition st ~transport ~composition:comp names
        (constant_line universe) (constant_line target) face mapped
        (Eval.apply st map base) rest
    with
    | Term.VDef (id, spine) when id = comp -> spine
    | _ -> raise Term.Mismatch
  in
  #(names.Term.endpoints, result)
