module Values = Reflection_values

(* Reduction unfolds module copies, including any fixed arguments added
   by a public opening. Leave the member itself and its operands intact. *)
let member_source (r : Values.run) term =
  let e = r.e in
  let changed = ref false in
  let expand head args =
    match head with
    | Term.Def id when id >= 0 -> (
        let member = Session.copied_from e.session id in
        if
          member < 0 || member >= id || (Term.global e.core id).sealed
          || Session.Ids.mem e.session.field_names id
        then None
        else
          let body = Quotation.let_body e r.token id args in
          match Term.spine_view [] body with
          | Term.Def target, _ when target = member ->
              changed := true;
              Some body
          | _ -> None)
    | _ -> None
  in
  let depth = Term.depth e.core in
  let result =
    Fun.protect
      ~finally:(fun () -> Term.restore_depth e.core depth)
      (fun () ->
        Quotation.map_variables ~expand e.core
          (fun bound i -> Term.var (bound + i))
          term)
  in
  if !changed then result else term

let operand (r : Values.run) (ctx : Session.ctx) arg domain =
  let term = member_source r arg in
  let source =
    if term == arg then Some arg
    else
      Option.map
        (Quotation.eta_contract r.e)
        (Quotation.macro_source r.e r.token ctx.level ctx.env term)
  in
  Option.bind source (fun t ->
      Quotation.reflect_tc_term ~operand:true r.e ctx r.kit t domain)

(* When reduction exposes a field but loses syntax inside the record,
   use its checked type to read just the arguments after the field. *)
let trailing_arguments (r : Values.run) (ctx : Session.ctx) slot receiver
    position id args =
  let e = r.e and core = r.e.core in
  let rec arguments acc ty = function
    | [] ->
        Option.map (Session.quote e ctx)
          (Reflected_clauses.projected_receiver r ctx slot receiver id
             (List.rev acc))
    | arg :: rest -> (
        Term.tick core;
        match Eval.force core ty with
        | Term.VPi (binder, domain, next)
          when not (binder.irrelevant || binder.erased) -> (
            match operand r ctx arg (lazy domain) with
            | Some t ->
                arguments
                  (Quotation.arg r.kit binder t :: acc)
                  (Eval.instantiate core next (Session.eval e ctx arg))
                  rest
            | None -> None)
        | _ -> None)
  in
  let prefix = List.rev (Term.EProj (position, id) :: receiver) in
  Option.bind
    (Session.spine_type e
       (Context.slot_type ctx slot)
       (Term.VRigid (slot, []))
       prefix)
    (fun ty -> arguments [] ty args)

(* A field on a rigid variable cannot reduce by record beta. Keep its
   trailing arguments as written, even when one is itself a redex. *)
let applied_field ~reduce (r : Values.run) (ctx : Session.ctx) source value sort
    =
  let e = r.e and core = r.e.core in
  let rec field id n = function
    | Term.EApp _ :: rest when n > 0 ->
        Term.tick core;
        field id (n - 1) rest
    | Term.EProj (position, found) :: receiver when n = 0 && found = id ->
        Some (position, receiver)
    | _ -> None
  in
  let rec matches slot written receiver =
    Term.tick core;
    match Term.spine_view [] written with
    | Term.Var i, args ->
        i = ctx.level - 1 - slot
        && List.compare_lengths args receiver = 0
        && List.for_all (function Term.EApp _ -> true | _ -> false) receiver
    | Term.Def id, args -> (
        match Session.Ids.find_opt e.session.fields id with
        | Some (record, _) -> (
            match
              Context.drop (Term.datatype_info core record).parameters args
            with
            | obj :: tail -> (
                match field id (List.length tail) receiver with
                | Some (_, prefix) -> matches slot obj prefix
                | _ -> false)
            | _ -> false)
        | None -> false)
    | _ -> false
  in
  let rec visit source =
    match Term.spine_view [] source with
    | Term.Def id, args
      when id >= 0
           && r.excluded = Values.No_exclusions
           && ctx.env == r.origin.env && r.kit.order = None && r.clause = None
           && r.inserted = []
           && not (r.speculating || Eval.rewriting_active core) -> (
        match Session.Ids.find_opt e.session.fields id with
        | Some (record, _) -> (
            let count = (Term.datatype_info core record).parameters in
            match (Context.drop count args, Eval.force core value) with
            | written :: (_ :: _ as tail), Term.VRigid (slot, spine)
              when slot >= 0 && slot < ctx.level
                   && Quotation.variable_slot core ctx.level ctx.env
                        (ctx.level - 1 - slot) -> (
                let reflect t =
                  Quotation.reflect_tc_term ~operand:true e ctx r.kit t sort
                in
                match field id (List.length tail) spine with
                | Some (position, receiver) ->
                    if matches slot written receiver then reflect source
                    else if
                      reduce
                      && List.for_all
                           (function Term.EProj _ -> true | _ -> false)
                           receiver
                    then
                      (* A projection chain has no intervening argument syntax
                         to lose. Its receiver can be a reducible alias. *)
                      let record =
                        Eval.quote core ctx.level (Term.VRigid (slot, receiver))
                      in
                      reflect
                        (List.fold_left
                           (fun f x ->
                             Term.tick core;
                             Term.App (f, x))
                           (Term.Proj (record, position, id))
                           tail)
                    else if reduce then
                      trailing_arguments r ctx slot receiver position id tail
                    else None
                | None -> None)
            | _ -> None)
        | None
          when Session.Ids.mem e.session.field_names id
               && Session.copied_from e.session id >= 0
               && not (Term.global core id).sealed -> (
            if not reduce then
              match Quotation.member_arguments e ctx r.kit id args with
              | Some (_ :: _) ->
                  Quotation.reflect_tc_term e ctx r.kit source sort
              | _ -> None
            else
              let body = Quotation.let_body e r.token id args in
              match Term.spine_view [] body with
              | Term.Def member, _
                when member < id && member = Session.copied_from e.session id ->
                  visit body
              | _ -> None)
        | None -> None)
    | _ -> None
  in
  try visit source
  with
  | Session.Error d
  when String.starts_with ~prefix:"unsupported:" d.Session.message
  ->
    None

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

type reduction = Projected of Term.value | Exclude of Values.exclusions

(* A singleton allow-list permits beta reduction of an original record
   projection. Check the entire reflected application before selecting
   the field, including parameters and the other constructor arguments.
   Leave a different bare definition at the head of the result. *)
let reduce (r : Values.run) ctx options computation =
  let e = r.e in
  let refuse () = Reflection_declarations.restricted r in
  let source () =
    match Eval.force e.core computation with
    | Term.VDef (op, spine)
      when List.assoc_opt op r.operations = Some "AGDATCMREDUCE" -> (
        match Values.arguments r spine with
        | [ term ] when Reflection_queries.can_reflect r term -> term
        | _ -> refuse ())
    | _ -> refuse ()
  in
  let select id =
    let record, slot =
      match
        ( Session.Ids.find_opt e.session.fields id,
          (Term.global e.core id).projection_status )
      with
      | Some field, Term.Projection_at _
        when Term.rewrite_rules_for e.core id = [] ->
          field
      | _ -> refuse ()
    in
    let info = Term.datatype_info e.core record in
    if
      info.projections.(slot) <> id
      || Term.irrelevant_field info slot
      || (Term.global e.core record).sealed
    then refuse ();
    let term = source () in
    let ty = Session.eval e ctx (Session.fresh_meta e ctx) in
    let checked = Reflected_terms.unreflect ~infer:true r ctx term ty in
    let checked = Unify.instantiate_solved e.core ctx.level checked in
    let receiver =
      match Term.spine_view [] checked with
      | Term.Def head, args
        when head = id && List.length args = info.parameters + 1 ->
          List.nth args info.parameters
      | _ -> refuse ()
    in
    match Term.spine_view [] receiver with
    | Term.Con c, fields
      when c = info.constructors.(0)
           && List.length fields = Array.length info.projections
           && Term.rewrite_rules_for e.core c = [] -> (
        match List.nth fields slot with
        | Term.Def other as field
          when other >= 0 && other <> id
               && Term.rewrite_rules_for e.core other = [] -> (
            match Quotation.reflect_tc_term e ctx r.kit field (lazy ty) with
            | Some out -> Session.eval e ctx out
            | None -> refuse ())
        | _ -> refuse ())
    | _ -> refuse ()
  in
  match Values.view r options with
  | Term.VCon (pair, [ flag; names ])
    when pair = Reflection_declarations.sigma_pair r
         && Reflection_queries.boolean r (Eval.force_operand e.core flag) -> (
      if r.excluded <> Values.No_exclusions || !(r.normalising) then refuse ();
      match Values.view r (Eval.force_operand e.core names) with
      | Term.VCon (cons, [ item; tail ]) when cons = r.kit.cons -> (
          match Values.view r (Eval.force_operand e.core tail) with
          | Term.VCon (nil, []) when nil = r.kit.nil ->
              Projected
                (select (Values.name r (Eval.force_operand e.core item)))
          | _ -> refuse ())
      | _ -> refuse ())
  | _ -> Exclude (Reflection_declarations.exclusions r options)
