module Values = Reflection_values
module Terms = Reflected_terms

let mentions_stand_in (r : Tc_run.t) value =
  let e = r.e in
  let rec go value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
    | Term.VDef (id, _) when id = Term.erased -> true
    | Term.VRigid (_, spine)
    | Term.VFlex (_, spine)
    | Term.VDef (_, spine)
    | Term.VBlocked (_, spine, _) ->
        List.exists
          (function
            | Term.EApp value -> go (Eval.force_operand e.core value)
            | Term.EProj _ -> false)
          spine
    | Term.VCon (_, fields) -> Eval.exists_value r.e.Session.core go fields
    | Term.VLam (_, closure) -> captures closure
    | Term.VPi (_, domain, closure) -> go domain || captures closure
    | Term.VSort _ | Term.VLit _ | Term.VLevel _ -> false
  and captures closure = Quotation.captures e.core go closure in
  go value

let mentions_level e value level =
  let quoted = Eval.quote e.Session.core (level + 1) value in
  Term.free_in 0 quoted

let completed_function core id =
  id >= 0
  &&
  match (Term.global core id).definition with
  | Term.Function { tree = Some (Term.Bind _); builtin = None; _ } -> true
  | _ -> false

let can_reflect (r : Tc_run.t) value =
  (not !(r.withheld)) || not (mentions_stand_in r value)

let quote_value (r : Tc_run.t) ctx ~normalising value type_ =
  let reflected =
    if normalising then Quotation.reflect_normal_form r.e ctx r.kit value type_
    else None
  in
  match reflected with
  | Some term -> Session.eval r.e ctx term
  | None -> Tc_run.withhold r ctx value type_

let inferred (r : Tc_run.t) ctx term =
  let e = r.e in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let checked = Terms.unreflect ~infer:true r ctx term type_ in
  (checked, type_)

let reflected_sort (r : Tc_run.t) ctx term =
  try Term.VSort (Kernel.core_sort r.e ctx term)
  with Kernel.Ill_typed reason ->
    Session.unsupported r.e r.token ("the sort of a reflected type: " ^ reason)

let sort_of (r : Tc_run.t) ctx type_ =
  reflected_sort r ctx (Eval.quote r.e.core ctx.Context.level type_)

(* [getType] quotes the checked signature. Evaluating it first could
   unfold an alias before the tactic inspects its name. *)
let get_type (r : Tc_run.t) (ctx : Session.ctx) id =
  let e = r.e in
  let free = Terms.free_parameters r ctx id in
  let _, type_ = Session.global_reference e ctx id free in
  let sort = lazy (sort_of r ctx type_) in
  let reflected =
    let signature = (Term.global e.core id).Term.type_ in
    let instantiated = Unify.instantiate_solved e.core 0 signature in
    match Quotation.signature_in_context e.core ctx free instantiated with
    | None -> None
    | Some term -> Quotation.reflect_tc_term e ctx r.kit term sort
  in
  match reflected with
  | Some term -> Session.eval e ctx term
  | None -> Tc_run.withhold r ctx type_ sort

(* A name and a reflected [Arg Type] as a binder and its domain. *)
let context_entry (r : Tc_run.t) ctx text argument =
  match Values.view r argument with
  | Term.VCon (id, [ info; type_ ]) when id = r.kit.arg ->
      let info = Eval.force_operand r.e.Session.core info in
      let type_ = Eval.force_operand r.e.Session.core type_ in
      let visibility, erased = Values.argument_mode r info in
      let domain, _ = Terms.type_of r ctx type_ in
      ( { (Term.explicit (Values.text_of r text)) with Term.visibility; erased },
        Session.eval r.e ctx domain )
  | value -> Values.non_canonical r ~value "argument"

let boolean (r : Tc_run.t) value =
  match
    ( Values.view r value,
      Session.builtin r.e "TRUE",
      Session.builtin r.e "FALSE" )
  with
  | Term.VCon (id, []), Some found, _ when id = found -> true
  | Term.VCon (id, []), _, Some found when id = found -> false
  | value, _, _ -> Values.non_canonical r ~value "boolean"

let bool_value (r : Tc_run.t) flag =
  Term.VCon (Values.need r.e r.token (if flag then "TRUE" else "FALSE"), [])

let defined_name id = Term.Name (Term.Defined_name id)

(* The binders of the fields of a record, after its parameters. *)
let field_binders e (info : Term.datatype) constructor =
  let rec binders count type_ =
    if count = 0 then []
    else
      match Eval.force e.Session.core type_ with
      | Term.VPi (binder, _, closure) ->
          binder
          :: binders (count - 1)
               (Eval.instantiate e.core closure Quotation.left_out)
      | _ -> raise (Term.Internal "record constructor telescope")
  in
  let _, fields =
    Quotation.skip e info.parameters
      (Term.global e.core constructor).Term.type_value
  in
  binders (Array.length info.projections) fields

(* Agda's [getDefinition]. A function's clauses are withheld: agx's case
   trees are not the clauses Agda reflects. *)
let definition (r : Tc_run.t) ctx id =
  let e = r.e in
  let reflected name fields =
    Term.VCon (Values.need e r.token name, Eval.rev_operands fields [])
  in
  let list items = Session.eval e ctx (Quotation.list r.kit items) in
  let datatype () =
    let info = Term.datatype_info e.core id in
    let free =
      Quotation.free_parameters e { r.kit with outer = ctx.Context.level } id
    in
    let name constructor = Term.Lit (defined_name constructor) in
    let constructors = List.map name (Array.to_list info.constructors) in
    reflected "AGDADEFINITIONDATADEF"
      [ Term.VLit (Term.Nat (info.parameters - free)); list constructors ]
  in
  let record () =
    let info = Term.datatype_info e.core id in
    let constructor = info.constructors.(0) in
    let field index binder =
      Quotation.arg r.kit binder
        (Term.Lit (defined_name info.projections.(index)))
    in
    let fields = List.mapi field (field_binders e info constructor) in
    reflected "AGDADEFINITIONRECORDDEF"
      [ Term.VLit (defined_name constructor); list fields ]
  in
  let constructor () =
    let data = (Session.constructor_of e id).Term.datatype in
    let quantity =
      if Session.Ids.mem e.session.erased id then r.kit.quantity_zero
      else r.kit.quantity
    in
    reflected "AGDADEFINITIONDATACONSTRUCTOR"
      [ Term.VLit (defined_name data); Term.VCon (quantity, []) ]
  in
  match (Term.global e.core id).Term.definition with
  | Term.Datatype _ -> (
      match Session.datatype_of e id with
      | Some { Term.record = true; _ } -> record ()
      | _ -> datatype ())
  | Term.Constructor _ -> constructor ()
  | Term.Axiom -> reflected "AGDADEFINITIONPOSTULATE" []
  | Term.Function _ when id = e.session.set_id ->
      reflected "AGDADEFINITIONPRIMITIVE" []
  | Term.Primitive _ -> reflected "AGDADEFINITIONPRIMITIVE" []
  | Term.Function _ ->
      reflected "AGDADEFINITIONFUNDEF" [ Tc_run.withheld_value r ]
