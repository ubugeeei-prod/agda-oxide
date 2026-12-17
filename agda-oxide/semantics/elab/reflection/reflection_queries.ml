module Values = Reflection_values
module Terms = Reflected_terms

(* Whether [value] holds a withheld term. *)
let mentions_stand_in (r : Values.run) value =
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
            | Term.EApp value ->
                let value = Eval.force_operand r.e.Session.core value in
                go value
            | Term.EProj _ -> false)
          spine
    | Term.VCon (_, fields) -> Eval.exists_value r.e.Session.core go fields
    | Term.VLam (_, closure) ->
        List.exists
          (fun cell -> go (Eval.force_operand r.e.Session.core cell))
          closure.Term.env
    | Term.VPi (_, domain, closure) ->
        go domain
        || List.exists
             (fun cell -> go (Eval.force_operand r.e.Session.core cell))
             closure.Term.env
    | Term.VSort _ | Term.VLit _ | Term.VLevel _ -> false
  in
  go value

(* Whether [value] mentions the variable at [level]. *)
let mentions_level e value level =
  let quoted = Eval.quote e.Session.core (level + 1) value in
  Term.free_in 0 quoted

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

(* Keep the checked application alongside its type. *)
let inferred (r : Values.run) ctx term =
  let e = r.e in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let checked = Terms.unreflect ~infer:true r ctx term type_ in
  (checked, type_)

(* Preserve the written tail of a definition's telescope after checking
   its application, including inserted implicits and module parameters.
   A tail that mentions any argument would require its unreduced syntax.
   Keep that case withheld, as well as eliminations through aliases. *)
let inferred_signature (r : Values.run) ctx checked sort =
  let core = r.e.core in
  let rec apply supplied arguments signature =
    Term.tick core;
    match (arguments, signature) with
    | [], Term.Pi _ when not (Term.free_in_prefix supplied signature) ->
        Quotation.reflect_tc_term r.e ctx r.kit signature sort
    | _ :: rest, Term.Pi (_, _, body) -> apply (supplied + 1) rest body
    | _ -> None
  in
  match Term.spine_view [] checked with
  | Term.Def id, arguments when id <> Term.erased ->
      let signature =
        Unify.instantiate_solved core 0 (Term.global core id).Term.type_
      in
      apply 0 arguments signature
  | _ -> None

let reflected_sort (r : Values.run) ctx term =
  try Term.VSort (Kernel.core_sort r.e ctx term)
  with Kernel.Ill_typed reason ->
    Session.unsupported r.e r.token ("the sort of a reflected type: " ^ reason)

let sort_of (r : Values.run) ctx type_ =
  reflected_sort r ctx (Eval.quote r.e.core ctx.Context.level type_)

(* A module reference supplies a prefix of the current context. Strip
   exactly those binders, preserving the written syntax of the result.
   Only plain variables can be transported by weakening alone. *)
let signature_in_context core (ctx : Context.t) free signature =
  let rec expose slot term =
    if slot = free then
      let extra = ctx.level - free in
      if free = 0 || extra = 0 then Some term
      else
        Some
          (Quotation.map_variables ~lambda_annotations:true core
             (fun bound index -> Term.var (bound + index + extra))
             term)
    else
      match term with
      | Term.Pi (_, _, body)
        when Quotation.variable_slot core ctx.level ctx.env
               (ctx.level - 1 - slot) ->
          Term.tick core;
          expose (slot + 1) body
      | _ -> None
  in
  expose 0 signature

(* [getType] quotes the checked signature. Evaluating it first could
   unfold an alias before the tactic inspects its name. *)
let get_type (r : Values.run) (ctx : Session.ctx) id =
  let e = r.e in
  let free = Quotation.free_parameters e { r.kit with outer = ctx.level } id in
  let _, type_ = Session.global_reference e ctx id free in
  let sort = lazy (sort_of r ctx type_) in
  let reflected =
    let signature = (Term.global e.core id).Term.type_ in
    let instantiated = Unify.instantiate_solved e.core 0 signature in
    match signature_in_context e.core ctx free instantiated with
    | None -> None
    | Some term -> Quotation.reflect_tc_term e ctx r.kit term sort
  in
  match reflected with
  | Some term -> Session.eval e ctx term
  | None -> Values.withhold r ctx type_ sort

(* A name and a reflected [Arg Type] as a binder and its domain. *)
let context_entry (r : Values.run) ctx text argument =
  match Values.view r argument with
  | Term.VCon (id, [ info; type_ ]) when id = r.kit.arg ->
      let info = Eval.force_operand r.e.Session.core info in
      let type_ = Eval.force_operand r.e.Session.core type_ in
      let visibility = Values.argument_info r info in
      let domain, _ = Terms.type_of r ctx type_ in
      ( { (Term.explicit (Values.text_of r text)) with Term.visibility },
        Session.eval r.e ctx domain )
  | value -> Values.non_canonical r ~value "argument"

let boolean (r : Values.run) value =
  match
    ( Values.view r value,
      Session.builtin r.e "TRUE",
      Session.builtin r.e "FALSE" )
  with
  | Term.VCon (id, []), Some found, _ when id = found -> true
  | Term.VCon (id, []), _, Some found when id = found -> false
  | value, _, _ -> Values.non_canonical r ~value "boolean"

let bool_value (r : Values.run) flag =
  Term.VCon (Values.need r.e r.token (if flag then "TRUE" else "FALSE"), [])

(* Agda's [getDefinition]. A function's clauses are withheld: agx's case
   trees are not the clauses Agda reflects. *)
let definition (r : Values.run) ctx id =
  let e = r.e in
  let constructor name fields =
    Term.VCon (Values.need e r.token name, Eval.rev_operands fields [])
  in
  let names ids =
    Session.eval e ctx
      (Quotation.list r.kit
         (List.map (fun id -> Term.Lit (Term.Name (Term.Defined_name id))) ids))
  in
  match (Term.global e.Session.core id).Term.definition with
  | Term.Datatype _ -> (
      let info = Term.datatype_info e.core id in
      let free =
        Quotation.free_parameters e { r.kit with outer = ctx.Context.level } id
      in
      match Session.datatype_of e id with
      | Some { Term.record = true; _ } ->
          let constructor_id = info.Term.constructors.(0) in
          let rec fields count type_ binders =
            if count = 0 then List.rev binders
            else
              match Eval.force e.core type_ with
              | Term.VPi (binder, _, closure) ->
                  fields (count - 1)
                    (Eval.instantiate e.core closure Quotation.left_out)
                    (binder :: binders)
              | _ -> raise (Term.Internal "record constructor telescope")
          in
          let _, rest =
            Quotation.skip e info.parameters
              (Term.global e.core constructor_id).Term.type_value
          in
          let binders = fields (Array.length info.projections) rest [] in
          let projections =
            List.mapi
              (fun index (binder : Term.binder) ->
                Quotation.arg r.kit binder
                  (Term.Lit
                     (Term.Name (Term.Defined_name info.projections.(index)))))
              binders
          in
          constructor "AGDADEFINITIONRECORDDEF"
            [
              Term.VLit (Term.Name (Term.Defined_name constructor_id));
              Session.eval e ctx (Quotation.list r.kit projections);
            ]
      | _ ->
          constructor "AGDADEFINITIONDATADEF"
            [
              Term.VLit (Term.Nat (info.parameters - free));
              names (Array.to_list info.constructors);
            ])
  | Term.Constructor _ ->
      let quantity =
        if Session.Ids.mem e.session.erased id then r.kit.quantity_zero
        else r.kit.quantity
      in
      constructor "AGDADEFINITIONDATACONSTRUCTOR"
        [
          Term.VLit
            (Term.Name
               (Term.Defined_name (Session.constructor_of e id).Term.datatype));
          Term.VCon (quantity, []);
        ]
  | Term.Axiom -> constructor "AGDADEFINITIONPOSTULATE" []
  | Term.Function _ when id = e.session.set_id ->
      constructor "AGDADEFINITIONPRIMITIVE" []
  | Term.Primitive _ -> constructor "AGDADEFINITIONPRIMITIVE" []
  | Term.Function _ ->
      constructor "AGDADEFINITIONFUNDEF" [ Values.withheld_value r ]
