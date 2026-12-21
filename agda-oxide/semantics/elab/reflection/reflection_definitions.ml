module Values = Reflection_values

(* Recover a single direct field reference under a module's only
   parameter. No pattern compilation or reduction may change the
   original clause, telescope or binder names. *)
let projection (r : Values.run) (ctx : Session.ctx) id =
  let e = r.e in
  let core = e.core and kit = r.kit in
  let entry = Term.global core id in
  let fallback () = Reflection_queries.definition r ctx id in
  match (entry.definition, entry.type_) with
  | ( Term.Function
        {
          tree =
            Some
              (Term.Bind
                (Term.Body (Term.App (Term.Def projection, Term.Var 0) as body)));
          builtin = None;
          _;
        },
      Term.Pi (binder, (Term.Def record as domain), result) )
    when ctx.level = 0 && (not entry.sealed) && (not !(r.normalising))
         && r.excluded = Values.No_exclusions
         && record >= 0
         && (not (Session.Ids.mem e.session.fields id))
         && Session.Ids.find_opt e.session.module_parameters id = Some 1
         && Quotation.free_parameters e kit id = 0
         &&
         match Session.Ids.find_opt e.session.fields projection with
         | Some (owner, field) when owner = record ->
             let info = Term.datatype_info core record in
             info.parameters = 0 && not (Term.irrelevant_field info field)
         | _ -> false -> (
      let inner =
        Session.bind e ctx binder.name binder (Session.eval e ctx domain)
      in
      match
        ( Quotation.reflect_tc_term e ctx kit domain
            (lazy (Term.global core record).type_value),
          Quotation.reflect_tc_term e inner kit body
            (lazy (Session.eval e inner result)) )
      with
      | Some ty, Some term ->
          let build name = Quotation.construct (Values.need e r.token name) in
          let telescope =
            Quotation.construct
              (Reflection_declarations.sigma_pair r)
              [ Term.Lit (Term.text binder.name); Quotation.arg kit binder ty ]
          in
          let pattern =
            Quotation.arg kit binder
              (build "AGDAPATVAR" [ Term.Lit (Term.Nat 0) ])
          in
          let clause =
            build "AGDACLAUSECLAUSE"
              [
                Quotation.list kit [ telescope ];
                Quotation.list kit [ pattern ];
                term;
              ]
          in
          Session.eval e ctx
            (build "AGDADEFINITIONFUNDEF" [ Quotation.list kit [ clause ] ])
      | _ -> fallback ())
  | _ -> fallback ()

(* A closed record binding retains the checked RHS in declaration order.
   Eager copattern compilation also builds a constructor application, but
   its auxiliary calls do not describe the clauses that were written. *)
let definition (r : Values.run) (ctx : Session.ctx) id =
  let e = r.e in
  let entry = Term.global e.core id in
  let fallback () = projection r ctx id in
  match entry.definition with
  | Term.Function { tree = Some (Term.Body body); builtin = None; _ }
    when (not entry.sealed) && (not !(r.normalising))
         && r.excluded = Values.No_exclusions
         && (not (Session.Ids.mem e.session.seals id))
         && (not (Session.Ids.mem e.session.copattern_fields id))
         && (not (Session.Ids.mem e.session.module_parameters id))
         && Session.copied_from e.session id < 0 -> (
      match Term.spine_view [] body with
      | Term.Con c, args when c >= 0 -> (
          let info = Term.constructor_info e.core c in
          match Session.datatype_of e info.datatype with
          | Some { Term.record = true; _ }
            when List.length args = info.fields
                 && (not (Term.global e.core c).sealed)
                 && not (Term.global e.core info.datatype).sealed -> (
              let term = Unify.instantiate_solved e.core 0 body in
              match
                Quotation.reflect_tc_term e ctx r.kit term
                  (lazy entry.type_value)
              with
              | None -> fallback ()
              | Some reflected ->
                  let build name =
                    Quotation.construct (Values.need e r.token name)
                  in
                  let empty = Term.Con r.kit.nil in
                  let clause =
                    build "AGDACLAUSECLAUSE" [ empty; empty; reflected ]
                  in
                  Session.eval e ctx
                    (build "AGDADEFINITIONFUNDEF"
                       [ Quotation.list r.kit [ clause ] ]))
          | _ -> fallback ())
      | _ -> fallback ())
  | _ -> fallback ()
