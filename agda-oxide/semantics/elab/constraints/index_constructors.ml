(* Constructors in an index: their fields as variables, the equations
   between the fields of equal constructors, and the head of an
   eta-expanded index. *)

(* Bind the fields of a constructor. Return the context with the fields,
   their values, newest first, and the type of the result. *)
let open_constructor e (outer : Session.ctx) constructor parameters =
  let rec open_fields ctx values type_ remaining =
    if remaining = 0 then (ctx, values, type_)
    else
      match Eval.force e.Session.core type_ with
      | Term.VPi (binder, domain, closure) ->
          let variable = Term.VRigid (ctx.Context.level, []) in
          let field =
            (* A proof is bound like any field, so a clause into Prop can
               match on it in turn. Its uses are checked as proofs. *)
            if binder.Term.irrelevant && not (Session.proposition e ctx domain)
            then
              (* Keep the checked field as evidence under the erased head.
                 A later implicit irrelevant argument may need this witness. *)
              Term.VDef
                (Term.erased, [ Term.EApp { Term.operand_raw = variable } ])
            else variable
          in
          open_fields
            (Session.bind e ctx "" binder domain)
            ({ Term.operand_raw = field } :: values)
            (Eval.instantiate e.core closure field)
            (remaining - 1)
      | _ -> raise (Term.Internal "constructor field telescope")
  in
  let type_ =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core constructor).Term.type_value parameters
  in
  open_fields outer [] type_ (Session.constructor_of e constructor).Term.fields

let constructor_equations (e : Session.state) ctx id left right rest =
  let index_fields =
    Option.value ~default:[||] (Session.constructor_of e id).Term.index_fields
  in
  let fields = Array.length index_fields in
  let certified =
    fields > 0 && List.length left = fields && List.length right = fields
  in
  let rec equations index pending left right =
    match (left, right) with
    | [], [] -> pending
    | ( { Term.operand_raw = Term.VDef (l, _) } :: ls,
        { Term.operand_raw = Term.VDef (r, _) } :: rs )
      when l = Term.erased && r = Term.erased ->
        (* Irrelevant evidence contributes no index equation. Retain
           relevant fields even when they are definitionally equal. *)
        equations (index + 1) pending ls rs
    | l :: ls, r :: rs ->
        let l = Eval.force_operand e.core l in
        let r = Eval.force_operand e.core r in
        let pending =
          if
            certified && index_fields.(index)
            && Unify.convertible e.core ctx.Context.level
                 (Session.refresh e ctx l) (Session.refresh e ctx r)
          then pending
          else (l, r) :: pending
        in
        equations (index + 1) pending ls rs
    | _ -> raise (Term.Internal "constructor equation arity")
  in
  equations 0 rest
    (Eval.observed_fields e.core left)
    (Eval.observed_fields e.core right)

(* [λ x → F x] is the same index as [F]. A projected field can also
   be the head. Only remove the fresh arguments in their original order.
   Keep the projections for the record and dependency checks below. *)
let eta_index_variable (e : Session.state) ctx value =
  match value with
  | Term.VLam _ ->
      let rec binders head level = function
        | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: rest
          when level > ctx.Context.level && slot = level - 1 ->
            Term.tick e.core;
            binders head (level - 1) rest
        | ([] | [ Term.EProj _ ] | [ Term.EProj _; Term.EProj _ ]) as prefix
          when level = ctx.level ->
            Term.VRigid (head, prefix)
        | _ -> value
      in
      let rec open_lambdas level = function
        (* Contracting an erased binder could hide an unrestricted use of
           the argument before checking the proposed solution. *)
        | Term.VLam ({ Term.erased = false; _ }, closure) ->
            Term.tick e.core;
            let body =
              Eval.instantiate e.core closure (Term.VRigid (level, []))
            in
            open_lambdas (level + 1) (Eval.force e.core body)
        | Term.VRigid (slot, spine) when slot < ctx.level ->
            binders slot level (Eval.observed_spine e.core spine)
        | _ -> value
      in
      open_lambdas ctx.level value
  | _ -> value
