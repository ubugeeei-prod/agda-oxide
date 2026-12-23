(* The clauses of a definition as [getDefinition] shows them, where the
   compiled definition no longer has the ones that were written. *)

module Values = Reflection_values

(* A definition by one clause, with reflected parts. *)
let single_clause (r : Tc_run.t) ctx ~telescope ~patterns body =
  let build name = Quotation.construct (Values.need r.e r.token name) in
  let list = Quotation.list r.kit in
  let clause =
    build "AGDACLAUSECLAUSE" [ list telescope; list patterns; body ]
  in
  Session.eval r.e ctx (build "AGDADEFINITIONFUNDEF" [ list [ clause ] ])

(* Whether [id] is a relevant field of [record], which has no parameters. *)
let is_plain_field (e : Session.state) record id =
  match Session.Ids.find_opt e.session.fields id with
  | Some (owner, field) when owner = record ->
      let info = Term.datatype_info e.core record in
      info.parameters = 0 && not (Term.irrelevant_field info field)
  | _ -> false

(* Recover a single direct field reference under a module's only
   parameter. No pattern compilation or reduction may change the
   original clause, telescope or binder names. *)
let projection (r : Tc_run.t) (ctx : Session.ctx) id =
  let e = r.e and kit = r.kit in
  let entry = Term.global e.core id in
  let clause (binder : Term.binder) domain record body result =
    let inner =
      Session.bind e ctx binder.name binder (Session.eval e ctx domain)
    in
    let record_type = lazy (Term.global e.core record).type_value in
    let result = lazy (Session.eval e inner result) in
    match
      ( Quotation.reflect_tc_term e ctx kit domain record_type,
        Quotation.reflect_tc_term e inner kit body result )
    with
    | Some domain, Some body ->
        let entry =
          Quotation.construct (Values.sigma_pair r)
            [
              Term.Lit (Term.text binder.name); Quotation.arg kit binder domain;
            ]
        in
        let variable =
          Quotation.construct
            (Values.need e r.token "AGDAPATVAR")
            [ Term.Lit (Term.Nat 0) ]
        in
        Some
          (single_clause r ctx ~telescope:[ entry ]
             ~patterns:[ Quotation.arg kit binder variable ]
             body)
    | _ -> None
  in
  let recovered =
    match (entry.definition, entry.type_) with
    | ( Term.Function
          {
            tree =
              Some
                (Term.Bind
                  (Term.Body (Term.App (Term.Def field, Term.Var 0) as body)));
            builtin = None;
            _;
          },
        Term.Pi (binder, (Term.Def record as domain), result) )
      when ctx.level = 0 && (not entry.sealed) && (not !(r.normalising))
           && Tc_run.unrestricted r && record >= 0
           && (not (Session.Ids.mem e.session.fields id))
           && Session.Ids.find_opt e.session.module_parameters id = Some 1
           && Quotation.free_parameters e kit id = 0
           && is_plain_field e record field ->
        clause binder domain record body result
    | _ -> None
  in
  match recovered with
  | Some definition -> definition
  | None -> Reflection_queries.definition r ctx id

(* Whether [body] applies the constructor of a transparent record to exactly
   its fields. *)
let builds_record (e : Session.state) body =
  match Term.spine_view [] body with
  | Term.Con id, arguments when id >= 0 -> (
      let info = Term.constructor_info e.core id in
      match Session.datatype_of e info.datatype with
      | Some { Term.record = true; _ } ->
          List.length arguments = info.fields
          && (not (Term.global e.core id).sealed)
          && not (Term.global e.core info.datatype).sealed
      | _ -> false)
  | _ -> false

(* A closed record binding retains the checked RHS in declaration order.
   Eager copattern compilation also builds a constructor application, but
   its auxiliary calls do not describe the clauses that were written. *)
let definition (r : Tc_run.t) (ctx : Session.ctx) id =
  let e = r.e in
  let entry = Term.global e.core id in
  let written =
    match entry.definition with
    | Term.Function { tree = Some (Term.Body body); builtin = None; _ }
      when (not entry.sealed) && (not !(r.normalising)) && Tc_run.unrestricted r
           && (not (Session.Ids.mem e.session.seals id))
           && (not (Session.Ids.mem e.session.copattern_fields id))
           && (not (Session.Ids.mem e.session.module_parameters id))
           && Session.copied_from e.session id < 0
           && builds_record e body ->
        let term = Unify.instantiate_solved e.core 0 body in
        Quotation.reflect_tc_term e ctx r.kit term (lazy entry.type_value)
    | _ -> None
  in
  match written with
  | Some body -> single_clause r ctx ~telescope:[] ~patterns:[] body
  | None -> projection r ctx id
