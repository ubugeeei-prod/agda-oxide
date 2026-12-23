(* Applications in weak head form, whose arguments have no known syntax. The
   head is shown and each argument stays opaque with its type. *)

let argument (r : Tc_run.t) (ctx : Session.ctx) binder value domain =
  let opaque = Tc_run.withhold r ctx value (lazy domain) in
  Quotation.arg r.kit binder (Eval.quote r.e.core ctx.level opaque)

(* The [values] that a head of type [type_] is applied to. *)
let arguments (r : Tc_run.t) ctx type_ values =
  let e = r.e in
  let rec visit shown type_ = function
    | [] -> List.rev shown
    | value :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, codomain) when not binder.irrelevant ->
            let reflected = argument r ctx binder value domain in
            let type_ = Eval.instantiate e.core codomain value in
            visit (reflected :: shown) type_ rest
        | _ -> Session.unsupported e r.token "the telescope of a reduced type")
  in
  visit [] type_ values

(* Reduction exposes the projection but does not normalize the arguments
   of its rigid receiver. Keep the receiver opaque with its actual type. *)
let projected_receiver (r : Tc_run.t) (ctx : Session.ctx) slot spine field
    trailing =
  let e = r.e and kit = r.kit in
  let core = e.core in
  let receiver_type =
    Session.spine_type e
      (List.nth ctx.types (ctx.level - 1 - slot))
      (Term.VRigid (slot, []))
      (List.rev spine)
  in
  let applied receiver_type =
    let record, _ = Session.Ids.find e.session.fields field in
    let free =
      Quotation.free_parameters e { kit with outer = ctx.level } record
    in
    let parameters, rest =
      Quotation.skip e (Term.datatype_info core record).parameters
        (Term.global core field).type_value
    in
    match Eval.force core rest with
    | Term.VPi (binder, _, _) when not binder.irrelevant ->
        let receiver =
          argument r ctx binder (Term.VRigid (slot, spine)) receiver_type
        in
        let omitted =
          List.map
            (fun parameter ->
              Quotation.arg kit parameter (Term.Con kit.unknown))
            (Context.drop free parameters)
        in
        let name = Term.Lit (Term.Name (Term.Defined_name field)) in
        let shown = Quotation.list kit (omitted @ (receiver :: trailing)) in
        Some (Session.eval e ctx (Quotation.construct kit.def [ name; shown ]))
    | _ -> None
  in
  Option.bind receiver_type applied

(* The outermost projection of the variable at [slot] applied to [spine], with
   the arguments after it. *)
let reduced_projection (r : Tc_run.t) ctx slot spine value type_ =
  let e = r.e in
  let rec project trailing = function
    | Term.EApp operand :: rest ->
        Term.tick e.core;
        project (operand :: trailing) rest
    | Term.EProj (_, field) :: receiver as projected
      when Session.Ids.mem e.session.fields field
           && Term.rewrite_rules_for e.core field = [] -> (
        match (trailing, receiver) with
        | [], [] ->
            Option.map (Session.eval e ctx)
              (Quotation.reflect_tc_term ~operand:true e ctx r.kit
                 (Eval.quote e.core ctx.level value)
                 type_)
        | [], _ -> projected_receiver r ctx slot receiver field []
        | _ ->
            let field_type =
              Session.spine_type e
                (Context.slot_type ctx slot)
                (Term.VRigid (slot, []))
                (List.rev projected)
            in
            Option.bind field_type (fun field_type ->
                List.map (Eval.force_operand e.core) trailing
                |> arguments r ctx field_type
                |> projected_receiver r ctx slot receiver field))
    | _ -> None
  in
  project [] spine
