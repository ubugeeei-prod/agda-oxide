(* An omitted tactic that starts by quoting an instance and blocks on it. The
   instance is resolved first, and the tactic resumes with its syntax. *)

module Values = Reflection_values

(* Keep other instance goals pending. A second binder tactic may itself
   need to see an unsolved instance. Retain the recorded terms of nested
   witnesses, including their hidden lambda binders. *)
let quoted_instance (r : Tc_run.t) (ctx : Context.t) first_meta meta spine
    instance type_ =
  let e = r.e in
  let core = e.core in
  let unavailable () =
    Session.unsupported e r.token "quotation of a blocked instance"
  in
  let owned, earlier =
    List.partition
      (fun goal ->
        Term.tick core;
        Metas.instance_meta goal >= first_meta)
      e.instance_obligations
  in
  e.instance_obligations <- owned;
  Fun.protect
    ~finally:(fun () ->
      e.instance_obligations <- e.instance_obligations @ earlier)
    (fun () -> Metas.settle_pending ~defer:true e);
  let witness id arguments =
    match Session.Ids.find_opt e.session.instance_terms id with
    | Some (count, term) when List.compare_length_with arguments count = 0 ->
        Some (Quotation.substitute core arguments term)
    | _ -> None
  in
  let expand head arguments =
    match head with
    | Term.Meta id when id >= first_meta -> witness id (List.rev arguments)
    | _ -> None
  in
  let variable = function
    | Term.EApp argument -> (
        match Eval.force_operand core argument with
        | Term.VRigid (slot, []) when slot >= 0 && slot < ctx.level ->
            Term.var (ctx.level - 1 - slot)
        | _ -> unavailable ())
    | _ -> unavailable ()
  in
  match witness meta (List.map variable spine) with
  | None -> unavailable ()
  | Some term -> (
      let term =
        Quotation.map_variables ~expand core
          (fun bound index -> Term.var (bound + index))
          term
      in
      let term, numbers =
        Quotation.instance_source e r.token ctx.level ctx.env term
      in
      if
        not
          (Unify.convertible core ctx.level instance (Session.eval e ctx term))
      then unavailable ();
      let kit = { r.kit with instance_binders = true } in
      match Resolved_arguments.instance_term r ctx kit term type_ with
      | Some source ->
          let source =
            if numbers then Resolved_arguments.withhold_numbers r ctx source
            else source
          in
          Session.eval e ctx source
      | None -> unavailable ())

(* A final omitted tactic can explicitly block on an instance whose
   carrier is determined by the result path. Try both the family and
   endpoints transactionally before retrying that instance. *)
let path_result (e : Session.state) ctx hole = function
  | Some (closure, expected) when Options.cubical e.options <> `None -> (
      let result = Eval.instantiate e.core closure (Session.eval e ctx hole) in
      match (Session.path_type e result, Session.path_type e expected) with
      | Some _, Some _ ->
          Unify.try_equate e.core ctx.Context.level result expected
      | _ -> false)
  | _ -> false

(* Only the initial bind prefix is replayable. A tactic can ask for an
   earlier instance and immediately block on that same meta. Keep its
   argument list opaque during this probe. No TC operation is executed. *)
let resume (r : Tc_run.t) ctx result hole computation =
  let e = r.e in
  let core = e.core in
  let waits next id =
    let meta = Term.Lit (Term.Metavariable id) in
    let reflected =
      Session.eval e ctx
        (Quotation.construct r.kit.meta [ meta; Term.Def Term.erased ])
    in
    match Values.operation r (Eval.apply core next reflected) with
    | Some "AGDATCMBLOCK", [ _; _; blocker ] ->
        Values.blocker_meta r blocker = Some id
    | _ -> false
  in
  let resolve id =
    Instances.resolve_blocker e id
    || (path_result e ctx hole result && Instances.resolve_blocker e id)
  in
  let rec prefix fuel (continuations : Tc_run.continuation) value =
    match (Values.operation r value, continuations) with
    | (Some "AGDATCMBIND", [ _; _; _; _; first; next ]), _ when fuel > 0 ->
        prefix (fuel - 1) (Then (next, continuations)) first
    | ( ( Some "AGDATCMQUOTETERM",
          [ _; type_; (Term.VFlex (id, spine) as instance) ] ),
        Then (next, _) )
      when (not (Term.meta_solved core id)) && waits next id ->
        let first_meta = Term.meta_count core in
        if resolve id then
          let quoted =
            quoted_instance r ctx first_meta id spine instance type_
          in
          Some (quoted, continuations)
        else None
    | _ -> None
  in
  prefix 8 Done computation
