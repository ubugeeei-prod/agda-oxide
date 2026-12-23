(* The written goal of a constructor's argument, from the signature of the
   function whose clause is being checked. *)

(* Whether the slots of a problem are the variables of its context in order,
   none of them an alias or a value that a split fixed. *)
let direct_slots (p : Session.problem) =
  let rec ordered count = function
    | [] -> count = p.flexible
    | (slot : Session.exposed) :: rest ->
        slot.exposed_slot = count - 1 && ordered (count - 1) rest
  in
  ordered p.ctx.level p.exposed

let written_target e ctx (p : Session.problem) =
  let core = e.Session.core in
  Quotation.signature_in_context core ctx p.ctx.level
    (Term.global core p.owner).type_

let first_goal e ctx (p : Session.problem) info target signature =
  Option.bind (written_target e ctx p) (fun written ->
      Generated_results.generated_parameter ~written e p info target signature)

(* The family that a transparent relation gives to a pair, with the arguments
   that its body refers to. Apply the relation to distinct rigid slots to
   track its arguments without normalising their written syntax. *)
let relation_family e (ctx : Session.ctx) ~sigma id arguments =
  let core = e.Session.core in
  let apply (fn, slot) _ =
    Term.tick core;
    (Eval.apply core fn (Term.VRigid (slot, [])), slot + 1)
  in
  let applied, _ =
    List.fold_left apply (Eval.eval core [] (Term.Def id), ctx.level) arguments
  in
  let written = Array.of_list arguments in
  let rec captured given = function
    | [] ->
        Term.tick core;
        Some (List.rev given)
    | operand :: rest -> (
        Term.tick core;
        match Eval.force_operand core operand with
        | Term.VRigid (slot, [])
          when slot >= ctx.level && slot - ctx.level < Array.length written ->
            captured (written.(slot - ctx.level) :: given) rest
        | _ -> None)
  in
  match Eval.force core applied with
  | Term.VDef (head, Term.EApp operand :: _) when head = sigma -> (
      match Eval.force_operand core operand with
      | Term.VLam (_, family) ->
          Option.map
            (fun given -> (given, family.body))
            (captured [] family.env)
      | _ -> None)
  | _ -> None

(* A pair's second argument can be a tactic. Recover the written
   family from the enclosing signature, preserving arguments to a
   transparent relation. Substitute only the checked first argument. *)
let pair_goal (r : Tc_run.t) (p : Session.problem) (info : Term.constructor)
    first =
  let e = r.e and sigma = info.datatype in
  let family written =
    match Term.spine_view [] written with
    | Term.Def id, [ _; _; _; Term.Lam (_, body) ] when id = sigma ->
        Some ([], body)
    | Term.Def id, arguments
      when id >= 0 && Term.rewrite_rules_for e.core id = [] ->
        relation_family e p.ctx ~sigma id arguments
    | _ -> None
  in
  match r.excluded with
  | Functions ids
    when p.owner >= 0 && p.boundaries = [] && direct_slots p
         && Session.builtin e "SIGMA" = Some sigma
         && Restricted_clauses.arithmetic e ids ->
      Option.bind (written_target e p.ctx p) family
      |> Option.map (fun (given, body) ->
             Quotation.substitute ~lambda_annotations:true e.core
               (first :: given) body)
  | _ -> None
