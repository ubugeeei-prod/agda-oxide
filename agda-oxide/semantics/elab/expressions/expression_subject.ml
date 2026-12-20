(* Looking up a subject can depend on fields of the very local whose
   type the action will infer. Specialize its class arguments only. The
   original obligation must still search all fields and supply evidence. *)
let specialize (e : Session.state) ctx goal candidate =
  let fresh (binder : Term.binder) domain =
    match Eval.force e.core domain with
    | Term.VDef (head, [])
      when head = Term.level_type && binder.visibility = Term.Implicit ->
        Context.fresh_meta e.core ctx
    | _ -> raise Term.Mismatch
  in
  Unify.trial ~commit:true e.core (fun () ->
      let tactics = ref [] in
      let _, result, premises =
        Instances.instantiate ~tactics e ctx ~fresh candidate
      in
      if !tactics <> [] || premises <> [] then raise Term.Mismatch;
      let solved = Term.solved_count e.core in
      Unify.equate_types e.core
        ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
        ctx.Context.level result goal;
      if Term.solved_count e.core = solved then raise Term.Mismatch)
  = Unify.Fits

let infer e obligation =
  let e = Instances.instance_origin e obligation in
  let ctx = obligation.Session.instance_ctx
  and goal = obligation.instance_goal in
  match Eval.force e.core goal with
  | Term.VDef (head, _)
    when (not obligation.instance_deferred)
         && (not (Instances.awaits_generalization e obligation))
         && (not (Options.backtracking_instance_search e.options))
         && obligation.instance_depth < Options.instance_search_depth e.options
         && Instances.collect e ctx ~relevant:true (Instances.Head_def head)
            = None -> (
      match Instances.index_candidates e ctx head with
      | None -> false
      | Some candidates -> (
          let #(_, checked, survivors) =
            Instances.select ~bound:false e ctx obligation.instance_token
              ~depth:obligation.instance_depth ~relevant:true goal candidates
          in
          match survivors with
          | [ candidate ]
            when (not (Instances.incoherent candidate))
                 && List.assq candidate checked = Unify.Fits ->
              specialize e ctx goal candidate
          | _ -> false))
  | _ -> false

let resolve_subject e id =
  match Instances.try_blocker e id with
  | `Resolved -> true
  | `Waiting ->
      Option.fold ~none:false ~some:(infer e) (Instances.find_instance e id)
  | `Other -> false

(* A function-like section can first invert its subject through a second
   instance. Search only the evidence applied to that subject, then use
   the resulting type to determine the next explicit binder. *)
let retry_action (e : Session.state) term blocker =
  let rec evidence = function
    | Term.App (fn, _) ->
        Term.tick e.core;
        evidence fn
    | Term.Meta id -> resolve_subject e id
    | _ -> false
  in
  let rec resolve = function
    | Term.App (fn, arg) ->
        Term.tick e.core;
        evidence arg || resolve fn
    | _ -> false
  in
  e.instance_obligations <> []
  && Options.cubical e.options <> `None
  &&
  match term with
  | Term.App (_, (Term.App _ as subject)) when resolve subject ->
      Metas.retry_equations e;
      Term.meta_solved e.core blocker || Instances.resolve_index e term blocker
  | _ -> false
