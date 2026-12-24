let rec record_expression (rules : Expression_context.checker) e ctx
    (expr : Parse.expr) fields modules expected =
  match expected with
  | Term.VBlocked (_, _, blocker) when blocker >= 0 ->
      (* A later operand can select the record by fixing a family index. *)
      postpone_record e ctx expr expected
  | Term.VFlex _ -> (
      match Heads.records_with_fields e fields with
      | _ :: _ :: _ -> postpone_record e ctx expr expected
      | candidates ->
          let inferred = record_candidate e ctx expr candidates in
          let term =
            construct_record rules e ctx expr fields modules inferred
          in
          Sizes.subtype e ctx expr.first inferred expected;
          term)
  | _ -> construct_record rules e ctx expr fields modules expected

and infer_record_expression rules e ctx (expr : Parse.expr) fields modules =
  match Heads.records_with_fields e fields with
  | _ :: _ :: _ ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (postpone_record e ctx expr type_, type_)
  | candidates ->
      let type_ = record_candidate e ctx expr candidates in
      (construct_record rules e ctx expr fields modules type_, type_)

and record_candidate e ctx (expr : Parse.expr) = function
  | [ found ] -> Heads.infer_record_type e ctx expr.first found
  | _ -> Session.fail e expr.first "no record in scope has the written fields"

and postpone_record ?base e ctx (expr : Parse.expr) expected =
  Term.set_origin e.Session.core expr.first;
  let constructor_meta = Term.meta_count e.core in
  let term = Metas.typed_meta e ctx expr.first expected in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = Session.eval e ctx term;
      constructor_type = expected;
      constructor_token = expr.first;
      constructor_candidates = [];
      constructor_operands =
        Session.Postponed_record
          {
            Session.record = expr;
            record_base = base;
            record_in = Session.lexical_state e;
          };
    }
    :: e.constructor_obligations;
  term

and check_record_update (rules : Expression_context.checker) e ctx
    (expr : Parse.expr) original fields expected =
  match expected with
  | Term.VFlex _ | Term.VBlocked _ ->
      let term, inferred =
        infer_record_update rules e ctx expr original fields
      in
      Sizes.subtype e ctx expr.first inferred expected;
      term
  | _ ->
      let original = rules.check e ctx original expected in
      update_record rules e ctx expr fields original expected

and infer_record_update (rules : Expression_context.checker) e ctx expr original
    fields =
  let term, type_ = rules.infer e ctx original in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  (* A later argument can fix the domain of [λ r → record r { … }].
     Keep the checked base and wait for its type. The fields alone
     cannot determine which record is being updated. *)
  let updated =
    match Eval.force e.core type_ with
    | Term.VFlex _ | Term.VBlocked _ ->
        postpone_record ~base:term e ctx expr type_
    | _ -> update_record rules e ctx expr fields term type_
  in
  (updated, type_)

and update_record (rules : Expression_context.checker) e (ctx : Context.t)
    (expr : Parse.expr) fields original type_ =
  let construct ctx slot =
    let inherit_field projection expected =
      let head (ctx : Context.t) =
        let record = Term.Var (ctx.level - 1 - slot) in
        let term, type_ =
          Heads.postfix_projection ~supplied:true e ctx expr.first record type_
            projection
        in
        Heads.Head_term (term, type_)
      in
      check_record_operand rules e ctx expr.first head expected
    in
    Heads.check_record ~inherit_field ~check:rules.check
      ~check_member:rules.check_record_member e ctx expr fields [] type_
  in
  match original with
  | Term.Var index -> construct ctx (ctx.level - 1 - index)
  | _ ->
      (* Bind the original once and make the let visible to term checking
         and termination through a typed auxiliary. *)
      let inner =
        Session.define e ctx "" (Term.explicit "") type_
          (Session.eval e ctx original)
      in
      let body = construct inner ctx.level in
      e.Session.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "update-%d" e.auxiliaries in
      let id =
        Session.add_function e ctx name (Session.quote_type e ctx type_)
      in
      let rec bind_prefix count tree =
        if count = 0 then tree else bind_prefix (count - 1) (Term.Bind tree)
      in
      Session.install e id
        (bind_prefix ctx.level (Term.Bound (original, Term.Body body)));
      e.group <- (id, expr.first) :: e.group;
      (match e.generalizing with
      | Some generalizing -> Session.capture_reference generalizing id
      | None -> ());
      fst (Heads.global_reference e ctx id ctx.level)

and construct_record (rules : Expression_context.checker) e ctx expr fields
    modules type_ =
  let modules = List.map (record_module rules e ctx) modules in
  Heads.check_record ~check:rules.check ~check_member:rules.check_record_member
    e ctx expr fields modules type_

and record_module (rules : Expression_context.checker) e ctx
    (entry : Parse.module_assignment) =
  let module AppliedModules = Applied_modules in
  let name = entry.module_name in
  let token = name.first in
  match Session.opened_module e name with
  | Some contents ->
      let filtered = Imports.apply_directive e token contents entry.directive in
      (* The target fields can constrain both the module arguments and local
         definitions in them, including the clauses of a copattern lambda.
         The enclosing declaration checks any obligations left over. *)
      let defer = e.Session.defer_local_types in
      e.defer_local_types <- true;
      let fields =
        Fun.protect
          ~finally:(fun () -> e.defer_local_types <- defer)
          (fun () ->
            AppliedModules.apply ~apply_arguments:rules.apply_arguments e ctx
              token contents filtered entry.arguments)
      in
      (token, fields)
  | None ->
      Session.fail e token
        ("no module " ^ Parse.name_text e.tokens name ^ " in scope")

and check_record_member rules e ctx token member expected =
  check_record_operand rules e ctx token
    (fun ctx -> Heads.head_of_entity e ctx token member)
    expected

and check_record_operand rules e ctx token head expected =
  let module Trees = Expression_trees in
  match Eval.force e.Session.core expected with
  | Term.VPi (binder, domain, closure)
    when binder.Term.visibility <> Term.Explicit ->
      let inner = Session.bind e ctx "" binder domain in
      let result =
        Eval.instantiate e.core closure (Term.VRigid (ctx.Context.level, []))
      in
      Term.Lam (binder, check_record_operand rules e inner token head result)
  | expected ->
      let origin =
        Mixfix.Leaf { Parse.first = token; last = token; form = Ident }
      in
      Trees.check_application_head rules e ctx origin token (head ctx) []
        expected
