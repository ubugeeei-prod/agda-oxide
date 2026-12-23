(* Erased fields of a pattern that a run-time index determines. *)

let rec has_erased count (binders : Term.binder list) =
  match binders with
  | binder :: rest when count > 0 ->
      binder.erased || has_erased (count - 1) rest
  | _ -> false

(* Mark the erased slots from [fresh] on that occur in [solution] at
   run-time positions. *)
let forced_slots (e : Session.state) (ctx : Session.ctx) ~fresh solution =
  let forced = Array.make (ctx.level - fresh) false in
  let rec visit value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VRigid (level, [])
      when level >= fresh && (Context.slot_binder ctx level).Term.erased ->
        forced.(level - fresh) <- true
    | Term.VCon (id, values) ->
        let info = Session.constructor_of e id in
        if
          List.length values = info.Term.fields
          && (not (Session.Ids.mem e.session.higher_inductive info.datatype))
          && not (Session.Ids.mem e.session.erased id)
        then
          visit_fields info.parameters (Term.global e.core id).Term.type_
            (List.rev values)
    | _ -> ()
  and visit_fields skip type_ values =
    match (type_, values) with
    | Term.Pi (_, _, body), _ when skip > 0 ->
        visit_fields (skip - 1) body values
    | Term.Pi (binder, _, body), value :: rest ->
        if not (binder.Term.erased || binder.irrelevant) then
          visit (Eval.force_operand e.core value);
        visit_fields 0 body rest
    | _ -> ()
  in
  visit solution;
  forced

(* Full constructor applications expose fields forced by run-time
   indices, even for records without eta. *)
let bind_forced_fields (e : Session.state) (ctx : Session.ctx) fresh slot
    solution =
  if
    slot >= fresh
    || (not (Options.erasure e.options))
    || e.compile_time > 0 || (Context.slot_binder ctx slot).Term.erased
    || not (has_erased (ctx.level - fresh) ctx.binders)
  then ctx
  else
    let forced = forced_slots e ctx ~fresh solution in
    let bind position (binder : Term.binder) =
      let level = ctx.level - position - 1 in
      if level >= fresh && forced.(level - fresh) then
        { binder with Term.erased = false }
      else binder
    in
    if Array.mem true forced then
      { ctx with Context.binders = List.mapi bind ctx.binders }
    else ctx
