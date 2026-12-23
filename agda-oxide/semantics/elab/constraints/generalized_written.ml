module Terms = Generalized_terms

(* An instance made for the type of another variable is named [q.K]. *)
let is_dependency name = String.contains name '.'

(* Whether a written variable stands for the metavariable. *)
let is_written e (g : Session.generalization) meta =
  List.exists
    (fun (_, value, _) ->
      Term.tick e.Session.core;
      match Eval.force e.core value with
      | Term.VFlex (written, _) -> meta = written
      | _ -> false)
    g.instances

(* A variable written in the signature can be solved to the instance
   made for another variable's type, as [K] to [q.K] when [q : K ⇨ K′]
   comes first. The argument keeps the written name, as in Agda, so that
   [{K = K}] still names it. *)
let written_name (e : Session.state) ctx (g : Session.generalization)
    ((meta, name, type_) as variable) =
  let stands_for_meta (other, written, _) =
    (not (is_dependency written))
    && Term.meta_solved e.core other
    &&
    match
      Eval.force e.core (Session.eval e ctx (Context.meta_term ctx other))
    with
    | Term.VFlex (found, _) -> Int.equal found meta
    | _ -> false
  in
  if not (is_dependency name) then variable
  else
    match List.find_opt stands_for_meta g.created with
    | Some (_, written, _) -> (meta, written, type_)
    | None -> variable

(* A written family P must remain a parameter. In [p : P a]
   compared with [f x], solving [P] to [λ _ → f.P x] would
   silently replace a family by one fixed fibre. Inspect only a
   direct application at an outer argument. An eta expansion
   [λ a → f.P a] still passes its own bound variable. *)
let is_fixed_fibre (core : Term.t) (ctx : Session.ctx) closure =
  let argument = Term.VRigid (ctx.level, []) in
  match Eval.force core (Eval.instantiate core closure argument) with
  | Term.VFlex (family, Term.EApp index :: spine)
    when core.metas.(family).kept && Terms.applies_context core ctx.level spine
    -> (
      match Eval.force core (Eval.force_operand core index) with
      | Term.VFlex (index, spine) ->
          core.metas.(index).kept && Terms.applies_context core ctx.level spine
      | _ -> false)
  | _ -> false

(* A written variable may be assigned to an implicit dependency.
   Two different written variables cannot use the same generalized
   argument. Check only assignments after settling the signature. *)
let check_assignments (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let core = e.core in
  let refuse_shared index meta (other, value, _) =
    Term.tick core;
    if index <> other then
      match Eval.force core value with
      | Term.VFlex (found, spine)
        when meta = found && Terms.applies_context core ctx.level spine ->
          Session.fail e g.token
            "distinct generalized variables cannot be identified"
      | _ -> ()
  in
  List.iter
    (fun (index, value, _) ->
      Term.tick core;
      match value with
      | Term.VFlex (assigned, _) when Term.meta_solved core assigned -> (
          match Eval.force core value with
          | Term.VFlex (meta, spine)
            when Terms.applies_context core ctx.level spine ->
              List.iter (refuse_shared index meta) g.instances
          | Term.VLam (binder, closure)
            when (not (binder.erased || binder.irrelevant))
                 && is_fixed_fibre core ctx closure ->
              Session.fail e g.token
                "a generalized family cannot be fixed at a single index"
          | _ -> ())
      | _ -> ())
    g.instances

let check_written_variable e ~constructor (g : Session.generalization)
    (_, value, type_) =
  let refuse message = Session.fail e g.token message in
  let is_level = function
    | Term.VDef (id, []) -> id = Term.level_type
    | _ -> false
  in
  Term.tick e.Session.core;
  match Eval.force e.core value with
  | (Term.VLevel (_, []) | Term.VRigid (_, [])) when is_level type_ ->
      refuse "a written universe level cannot be fixed"
  | Term.VCon (id, _) -> (
      match
        Session.datatype_of e (Session.constructor_of e id).Term.datatype
      with
      | Some { Term.record = false; _ } ->
          refuse "a generalized variable cannot be fixed to a data constructor"
      | _ -> ())
  | Term.VRigid (slot, []) when constructor && slot >= 0 && slot < g.outer.level
    ->
      refuse
        "a generalized constructor variable cannot be identified with a \
         parameter"
  | _ -> ()

(* A written variable cannot specialize to a data constructor. Record
   constructors may represent eta expansion. In a constructor signature,
   a fresh field is also distinct from every parameter. *)
let check_written_variables e ~constructor (g : Session.generalization) =
  List.iter (check_written_variable e ~constructor g) g.instances
