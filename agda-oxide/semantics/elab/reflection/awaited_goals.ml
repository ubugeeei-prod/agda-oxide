(* A macro that fills its goal: the goal is settled first, or the macro waits
   when it asks to block on it. *)

module Runs = Hole_runs

(* Only recognize an explicit request to block on the inferred goal.
   Follow the initial binds without executing any other TC operations.
   A tactic that rejects a flexible goal must not see its later solution. *)
let blocks_on_goal (r : Tc_run.t) ctx tactic hole target =
  let core = r.e.core in
  let operation = Reflection_values.operation r in
  let reflected meta =
    Session.eval r.e ctx
      (Term.App
         ( Term.App (Term.Con r.kit.meta, Term.Lit (Term.Metavariable meta)),
           Term.Con r.kit.nil ))
  in
  let rec blocked fuel computation =
    if fuel = 0 then false
    else
      match operation computation with
      | Some "AGDATCMBIND", [ _; _; _; _; first; _ ] -> blocked (fuel - 1) first
      | Some "AGDATCMBLOCK", [ _; _; blocker ] ->
          Reflection_values.blocker_meta r blocker = Some target
      | _ -> false
  in
  let goal = reflected hole in
  match operation (Eval.apply_tactic core ctx.Context.env tactic goal) with
  | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; body ]
    when Reflection_queries.boolean r flag -> (
      match operation body with
      | Some "AGDATCMBIND", [ _; _; _; _; first; next ] -> (
          match operation first with
          | Some "AGDATCMINFERTYPE", [ inspected ] when inspected == goal ->
              blocked 8 (Eval.apply core next (reflected target))
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A metavariable applied to further arguments would need those
   arguments in its reflected spine. Only handle the original hole. *)
let bare_goal (e : Session.state) target spine =
  List.for_all (function Term.EApp _ -> true | _ -> false) spine
  && List.exists
       (fun (goal : Session.obligation) ->
         Term.tick e.core;
         match goal.obligation_meta with
         | Term.VFlex (meta, arguments) when meta = target ->
             List.compare_lengths spine arguments = 0
         | _ -> false)
       e.obligations

(* An equality endpoint may depend on a postponed family equation or
   project from an instance whose carrier a later operand fixed.
   Resolve those constraints before the macro reflects the goal. *)
let settle (e : Session.state) expected =
  let has_open_operand () = e.operand_goal <> None && e.obligations <> [] in
  if
    (e.instance_obligations <> []
    || Term.postponed e.core <> []
    || has_open_operand ())
    && Tc_run.settles e
    && (not (Eval.rewriting_active e.core))
    && (Option.is_some e.operand_goal
       || Option.is_some (Session.path_type e expected)
       ||
       match Eval.force e.core expected with
       | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
       | _ -> false)
  then
    if Term.postponed e.core <> [] then Metas.settle_pending ~defer:false e
    else if has_open_operand () then Metas.settle_pending ~defer:true e
    else ignore (Metas.settle_instances e)

(* Run the tactic of a macro without further arguments on its goal. *)
let solve (r : Tc_run.t) (ctx : Context.t) macro ~bare tactic expected =
  let e = r.e and token = r.token in
  settle e expected;
  let meta = Term.meta_count e.core in
  let hole = Metas.typed_meta e ctx token expected in
  let atom = { Parse.first = token; last = token; form = Parse.Ident } in
  let is_written_here () =
    match Session.find_entity e atom with
    | Some (Session.Global { id; _ }) -> id = macro
    | _ -> false
  in
  let waits_for_relation target =
    (not (Term.meta_frozen e.core target || Eval.rewriting_active e.core))
    && (match e.operand_goal with
       | Some (origin, _, _) -> origin = token
       | None -> false)
    && is_written_here ()
    && Relation_probes.blocks_on_relation r ctx tactic hole expected target
  in
  let waits_for_goal target spine =
    bare_goal e target spine && is_written_here ()
    && blocks_on_goal r ctx tactic meta target
  in
  let postpone operand =
    ignore
      (Expression.postpone_lambda ?operand ~placeholder:(meta, hole) e ctx atom
         expected)
  in
  (match Eval.force e.core expected with
  | Term.VFlex (target, Term.EApp _ :: Term.EApp _ :: _)
    when bare && Tc_run.settles e && waits_for_relation target ->
      postpone e.operand_goal
  | Term.VFlex (target, spine)
    when bare && Tc_run.settles e && waits_for_goal target spine ->
      postpone None
  | _ ->
      (* Explicit macro arguments have already been quoted in their
         original scope. Only remap a closed tactic. *)
      let r =
        if bare then
          { r with kit = { r.kit with order = Quotation.context_order e ctx } }
        else r
      in
      Runs.run_on_hole r ctx
        (Eval.apply_tactic e.core ctx.env tactic)
        hole expected);
  (hole, expected)
