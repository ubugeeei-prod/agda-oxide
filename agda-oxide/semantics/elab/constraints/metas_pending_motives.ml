let is_variable core operand =
  match Eval.force core (Eval.force_operand core operand) with
  | Term.VRigid (_, []) -> true
  | _ -> false

(* Whether a blocked call to [head] is one that the caller waits for: that of
   another function, or, for a split at [split], a call of [id] that is
   still applied to a variable there. *)
let waits_for_call ?split core id head spine =
  match split with
  | None -> head <> id
  | Some slot -> (
      head = id
      &&
      let count = List.length spine in
      Term.charge core count;
      slot >= 0 && slot < count
      &&
      match List.nth spine (count - 1 - slot) with
      | Term.EApp argument -> is_variable core argument
      | _ -> false)

(* A partial constructor passed to dependent application has
   type [(x : A) → ?T Γ x]. Only its own freshly bound argument
   can expose that same pending family. *)
let awaits_partial_constructor core meta level result =
  let point = Term.VRigid (level, []) in
  match Eval.force core (Eval.instantiate core result point) with
  | Term.VFlex (other, Term.EApp argument :: _) when meta = other -> (
      match Eval.force core (Eval.force_operand core argument) with
      | Term.VRigid (slot, []) -> slot = level
      | _ -> false)
  | _ -> false

(* Whether an overloaded constructor is chosen by the family [meta]. *)
let awaits_family ?split core meta (choice : Session.constructor_obligation) =
  Term.tick core;
  match choice.constructor_candidates with
  | _ :: _ :: _ -> (
      match Eval.force core choice.constructor_type with
      | Term.VFlex (other, _) -> Option.is_none split && meta = other
      | Term.VPi (binder, _, result)
        when binder.visibility = Term.Explicit
             && (not (binder.erased || binder.irrelevant))
             && core.operand_capture = None
             && not (Eval.rewriting_active core) ->
          awaits_partial_constructor core meta choice.constructor_ctx.level
            result
      | _ -> false)
  | _ -> false

(* A case result [?T Γ (f xs) = D] may determine an overloaded
   constructor only after f receives its clauses. A split on a variable
   can leave a neutral call, while a constant body may expose a constructor. *)
let pending_motive ?split (e : Session.state) id =
  let core = e.core in
  let is_pending_call head spine blocker =
    head >= 0
    && blocker = Term.undefined head
    && Session.is_pending e head
    && waits_for_call ?split core id head spine
  in
  let blocked left right =
    match (Eval.force core left, Eval.force core right) with
    | Term.VFlex (meta, Term.EApp index :: _), Term.VDef (data, _)
      when data >= 0 && Option.is_some (Session.datatype_of e data) -> (
        match Eval.force core (Eval.force_operand core index) with
        | Term.VBlocked (head, (Term.EApp _ :: _ as spine), blocker) ->
            is_pending_call head spine blocker
            && List.exists
                 (awaits_family ?split core meta)
                 e.constructor_obligations
        | _ -> false)
    | _ -> false
  in
  e.constructor_obligations <> []
  && e.pending <> []
  && List.exists
       (fun (equation : Term.postponed) ->
         Term.tick core;
         (not equation.guarded)
         && (blocked equation.left equation.right
            || blocked equation.right equation.left))
       (Term.postponed core)
