module Values = Reflection_values
module Terms = Reflected_terms

(* Whether [value] holds a withheld term. *)
let mentions_stand_in (r : Values.run) value =
  let e = r.e in
  let rec go value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VCall _ | Core.VField_transport _ -> assert false
    | Core.VDef (id, _) when id = Core.erased -> true
    | Core.VRigid (_, spine)
    | Core.VFlex (_, spine)
    | Core.VDef (_, spine)
    | Core.VBlocked (_, spine, _) ->
        List.exists
          (function
            | Core.EApp value ->
                let value = Core.force_operand r.e.Session.core value in
                go value
            | Core.EProj _ -> false)
          spine
    | Core.VCon (_, fields) -> Core.exists_value r.e.Session.core go fields
    | Core.VLam (_, closure) ->
        List.exists
          (fun cell -> go (Core.force_operand r.e.Session.core cell))
          closure.Core.env
    | Core.VPi (_, domain, closure) ->
        go domain
        || List.exists
             (fun cell -> go (Core.force_operand r.e.Session.core cell))
             closure.Core.env
    | Core.VSort _ | Core.VLit _ | Core.VLevel _ -> false
  in
  go value

(* Whether [value] mentions the variable at [level]. *)
let mentions_level e value level =
  let quoted = Core.quote e.Session.core (level + 1) value in
  Core.free_in 0 quoted

let can_reflect (r : Values.run) value =
  (not !(r.withheld)) || not (mentions_stand_in r value)

let quote_value (r : Values.run) ctx ~normalising value type_ =
  let reflected =
    if normalising then Quotation.reflect_normal_form r.e ctx r.kit value type_
    else None
  in
  match reflected with
  | Some term -> Session.eval r.e ctx term
  | None -> Values.withhold r ctx value type_

(* Agda's [inferExpr] of a reflected term: its type. *)
let inferred (r : Values.run) ctx term =
  let e = r.e in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  ignore (Terms.unreflect ~infer:true r ctx term type_);
  type_

let reflected_sort (r : Values.run) ctx term =
  try Core.VSort (Kernel.core_sort r.e ctx term)
  with Kernel.Ill_typed reason ->
    Session.unsupported r.e r.token ("the sort of a reflected type: " ^ reason)

let sort_of (r : Values.run) ctx type_ =
  reflected_sort r ctx (Core.quote r.e.core ctx.Context.level type_)

(* A name and a reflected [Arg Type] as a binder and its domain. *)
let context_entry (r : Values.run) ctx text argument =
  match Values.view r argument with
  | Core.VCon (id, [ info; type_ ]) when id = r.kit.arg ->
      let info = Core.force_operand r.e.Session.core info in
      let type_ = Core.force_operand r.e.Session.core type_ in
      let visibility = Values.argument_info r info in
      let domain, _ = Terms.type_of r ctx type_ in
      ( { (Core.explicit (Values.text_of r text)) with Core.visibility },
        Session.eval r.e ctx domain )
  | value -> Values.non_canonical r ~value "argument"

let boolean (r : Values.run) value =
  match
    ( Values.view r value,
      Session.builtin r.e "TRUE",
      Session.builtin r.e "FALSE" )
  with
  | Core.VCon (id, []), Some found, _ when id = found -> true
  | Core.VCon (id, []), _, Some found when id = found -> false
  | value, _, _ -> Values.non_canonical r ~value "boolean"

let bool_value (r : Values.run) flag =
  Core.VCon (Values.need r.e r.token (if flag then "TRUE" else "FALSE"), [])

(* Agda's [getDefinition]. A function's clauses are withheld: agx's case
   trees are not the clauses Agda reflects. *)
let definition (r : Values.run) ctx id =
  let e = r.e in
  let constructor name fields =
    Core.VCon (Values.need e r.token name, Core.rev_operands fields [])
  in
  let names ids =
    Session.eval e ctx
      (Quotation.list r.kit
         (List.map (fun id -> Core.Lit (Core.Name (Core.Defined_name id))) ids))
  in
  match (Core.global e.Session.core id).Core.definition with
  | Core.Datatype _ -> (
      let info = Core.datatype_info e.core id in
      let free =
        Quotation.free_parameters e { r.kit with outer = ctx.Context.level } id
      in
      match Session.datatype_of e id with
      | Some { Core.record = true; _ } ->
          let constructor_id = info.Core.constructors.(0) in
          let rec fields count type_ binders =
            if count = 0 then List.rev binders
            else
              match Core.force e.core type_ with
              | Core.VPi (binder, _, closure) ->
                  fields (count - 1)
                    (Core.instantiate e.core closure Quotation.left_out)
                    (binder :: binders)
              | _ -> raise (Core.Internal "record constructor telescope")
          in
          let _, rest =
            Quotation.skip e info.parameters
              (Core.global e.core constructor_id).Core.type_value
          in
          let binders = fields (Array.length info.projections) rest [] in
          let projections =
            List.mapi
              (fun index (binder : Core.binder) ->
                Quotation.arg r.kit binder
                  (Core.Lit
                     (Core.Name (Core.Defined_name info.projections.(index)))))
              binders
          in
          constructor "AGDADEFINITIONRECORDDEF"
            [
              Core.VLit (Core.Name (Core.Defined_name constructor_id));
              Session.eval e ctx (Quotation.list r.kit projections);
            ]
      | _ ->
          constructor "AGDADEFINITIONDATADEF"
            [
              Core.VLit (Core.Nat (info.parameters - free));
              names (Array.to_list info.constructors);
            ])
  | Core.Constructor _ ->
      let quantity =
        if Session.Ids.mem e.session.erased id then r.kit.quantity_zero
        else r.kit.quantity
      in
      constructor "AGDADEFINITIONDATACONSTRUCTOR"
        [
          Core.VLit
            (Core.Name
               (Core.Defined_name (Session.constructor_of e id).Core.datatype));
          Core.VCon (quantity, []);
        ]
  | Core.Axiom -> constructor "AGDADEFINITIONPOSTULATE" []
  | Core.Function _ when id = e.session.set_id ->
      constructor "AGDADEFINITIONPRIMITIVE" []
  | Core.Primitive _ -> constructor "AGDADEFINITIONPRIMITIVE" []
  | Core.Function _ ->
      constructor "AGDADEFINITIONFUNDEF" [ Values.withheld_value r ]
