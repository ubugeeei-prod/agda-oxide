let waits_for_empty_domain, waits_for_lambda_domain =
  Expression_context.(waits_for_empty_domain, waits_for_lambda_domain)

let waits_for_instance, waits_for_telescope, waits_for_domain =
  Expression_waiting.(waits_for_instance, waits_for_telescope, waits_for_domain)

let leading_variable, path_boundary =
  Expression_systems.(leading_variable, path_boundary)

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
            record_scope = e.scope;
            record_fixities = e.fixities;
            record_notations = e.field_notations;
            record_erasing = e.erasing;
            record_compile_time = e.compile_time;
            record_instances = e.scoped_instances;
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
      let id = Session.add_function e ctx name (Session.quote e ctx type_) in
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

(* A local helper can infer A and B from its use. In a lambda over
   a predicate on A and an element of B (in either order), wait for
   that information before looking up instance fields on the element. *)
let open_pair_domains (e : Session.state) ctx (expr : Parse.expr) expected =
  let flexible = function
    | Term.VFlex (meta, _) -> not (Term.meta_frozen e.core meta)
    | _ -> false
  in
  match (expr.form, Eval.force e.core expected) with
  | ( Parse.Lambda
        ( [
            {
              visibility = Explicit;
              type_ = None;
              pattern = None;
              names = [ _ ];
              _;
            };
            {
              visibility = Explicit;
              type_ = None;
              pattern = None;
              names = [ _ ];
              _;
            };
          ],
          _ ),
      Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) ) -> (
      let open_function = function
        | Term.VPi ({ visibility = Term.Explicit; _ }, input, _) ->
            flexible (Eval.force e.core input)
        | _ -> false
      in
      let first = Eval.force e.core domain in
      match
        Eval.force e.core
          (Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, [])))
      with
      | Term.VPi ({ visibility = Term.Explicit; _ }, next, _) ->
          let second = Eval.force e.core next in
          (open_function first && flexible second)
          || (flexible first && open_function second)
      | _ -> false)
  | _ -> false

(* Check a postponed lambda once its domain is known, or, with [force],
   as it stands. *)
let rec resolve_lambda (rules : Expression_context.checker) ~force e obligation
    =
  let module Binders = Expression_binders in
  let module Systems = Expression_systems in
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda
      {
        lambda;
        lambda_tree;
        lambda_scope;
        lambda_fixities;
        lambda_notations;
        lambda_erasing;
        lambda_compile_time;
        lambda_instances;
        lambda_operand;
      } -> (
      let ctx = obligation.constructor_ctx in
      let clauses =
        match lambda.form with
        | Parse.Ext_lambda (_, clauses) -> clauses
        | _ -> []
      in
      let scope, fixities, notations, erasing, compile_time =
        ( e.Session.scope,
          e.fixities,
          e.field_notations,
          e.erasing,
          e.compile_time )
      in
      e.scope <- lambda_scope;
      e.fixities <- lambda_fixities;
      e.field_notations <- lambda_notations;
      e.erasing <- lambda_erasing;
      e.compile_time <- lambda_compile_time;
      let saved_operand = e.operand_goal in
      Option.iter (fun goal -> e.operand_goal <- Some goal) lambda_operand;
      let system = leading_variable e clauses <> None in
      let needs_carrier =
        match lambda.form with
        (* A typed binder rules out a path lambda. Once the other
           operands have had their turn, use its annotation to rules.infer
           the function type before splitting a path clause. *)
        | Parse.Lambda
            ( { visibility = Explicit; type_ = Some _; pattern = None; _ } :: _,
              _ ) ->
            false
        | Parse.Lambda _ -> true
        | _ -> false
      in
      let restore () =
        e.scope <- scope;
        e.fixities <- fixities;
        e.field_notations <- notations;
        e.erasing <- erasing;
        e.operand_goal <- saved_operand;
        e.compile_time <- compile_time
      in
      if
        (not force)
        && ((match lambda_operand with
            | Some (_, _, (Term.VFlex _ as ty)) -> (
                match Eval.force e.core ty with
                | Term.VFlex _ -> true
                | _ -> false)
            | Some (_, Term.App (Term.Con _, arg), _) -> (
                match Eval.force e.core (Session.eval e ctx arg) with
                | Term.VFlex _ -> true
                | _ -> false)
            | _ -> false)
           || (match lambda.form with
              | Parse.Absurd_lambda visibility ->
                  waits_for_empty_domain e ctx
                    (Operators.visibility_of visibility)
                    obligation.constructor_type
              | Parse.Lambda _
                when waits_for_instance e obligation.constructor_type ->
                  true
              | Parse.Lambda ({ pattern = Some p; _ } :: _, _) ->
                  Expression_waiting.waits_for_record_domain e ctx p
                    obligation.constructor_type
                  || waits_for_telescope e ctx obligation.constructor_type
                  || Options.cubical e.options <> `None
                     && waits_for_lambda_domain e ctx lambda
                          obligation.constructor_type
              | Parse.Lambda _
                when Expression_context.waits_for_second_binder e ctx lambda
                       obligation.constructor_type ->
                  true
              | Parse.Lambda _ when Options.cubical e.options <> `None ->
                  open_pair_domains e ctx lambda obligation.constructor_type
                  || waits_for_lambda_domain e ctx lambda
                       obligation.constructor_type
              | Parse.Ident when Option.is_none lambda_tree -> (
                  match Eval.force e.core obligation.constructor_type with
                  | Term.VFlex _ -> true
                  | _ -> false)
              | Parse.Raw_app _ | Parse.Ident ->
                  (match lambda_tree with
                  | None -> false
                  | Some tree ->
                      Option.is_some
                        (Heads.pending_macro e ctx tree
                           obligation.constructor_type)
                      || Expression_waiting.waits_for_map e ctx
                           obligation.constructor_type)
                  || Expression_waiting.waits_for_hidden_head e ctx lambda
                  (* Other terms are postponed for reasons of their own. *)
                  || (match
                        match lambda_tree with
                        | Some tree -> tree
                        | None -> Operators.tree_of e ctx lambda
                      with
                     | Mixfix.Section _ -> true
                     | _ -> false)
                     && Expression_context.waits_for_section ~leading:true e
                          obligation.constructor_type
              | _ -> waits_for_domain e ctx clauses obligation.constructor_type)
           || (system || needs_carrier)
              &&
              match Eval.force e.core obligation.constructor_type with
              | Term.VFlex _ -> true
              | _ -> false)
      then (
        restore ();
        false)
      else
        let term =
          (* It belongs to the declaration being finished, which settles
             what the lambda leaves, including the equations it waited on. *)
          (* A section can outlive a let with anonymous instances. Resolve
             it in the same instance scope as its other operands. *)
          let instances = e.scoped_instances in
          e.scoped_instances <- lambda_instances;
          e.nesting <- e.nesting + 1;
          Fun.protect
            ~finally:(fun () ->
              e.nesting <- e.nesting - 1;
              e.scoped_instances <- instances;
              restore ())
            (fun () ->
              if system then
                Systems.check_variable_then_system ~check:rules.check e ctx
                  lambda clauses obligation.constructor_type
              else
                match lambda.form with
                | Parse.Lambda (bindings, body) ->
                    Binders.check_lambda rules e ctx lambda.first
                      (Operators.lambda_names e bindings)
                      body obligation.constructor_type
                | Parse.Raw_app _ | Parse.Ident ->
                    (* Replay the original section directly, including
                       when a forced retry still has a flexible domain. *)
                    rules.check_tree e ctx
                      (match lambda_tree with
                      | Some tree -> tree
                      | None -> Operators.tree_of e ctx lambda)
                      obligation.constructor_type
                | _ ->
                    e.hooks.extended_lambda e ctx lambda
                      obligation.constructor_type)
        in
        Term.set_origin e.core obligation.constructor_token;
        let value = Session.eval e ctx term in
        (* A nested split can refine a variable in an earlier index.
           The helper captures the whole context, but the placeholder
           takes only accessible slots. Read the captures in the final
           branch context before solving the placeholder. *)
        let value =
          match lambda.form with
          | Parse.Ext_lambda _ when List.exists not ctx.bound ->
              Context.refresh e.core ctx value
          | _ -> value
        in
        match
          Unify.equate e.core ctx.Context.level
            obligation.constructor_placeholder value
        with
        | () -> true
        | exception Term.Mismatch ->
            Session.fail e obligation.constructor_token
              "lambda conflicts with the expected result")
  | _ -> false

and resolve_constructor rules e obligation =
  let module Arguments = Expression_arguments in
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda _ -> resolve_lambda rules ~force:false e obligation
  | Session.Postponed_record record -> resolve_record rules e obligation record
  | Session.Postponed_projection
      {
        projection_receiver;
        projection_receiver_type;
        projection_candidates;
        projection_last;
        projection_checked;
        projection_erasing;
        projection_compile_time;
      } -> (
      Term.tick e.Session.core;
      match Heads.force_indexed_type e projection_receiver_type with
      | Term.VFlex _ | Term.VBlocked _ -> false
      | type_ ->
          let ctx = obligation.constructor_ctx in
          let token = obligation.constructor_token in
          let erasing, compile_time = (e.erasing, e.compile_time) in
          e.erasing <- projection_erasing;
          e.compile_time <- projection_compile_time;
          Fun.protect
            ~finally:(fun () ->
              e.erasing <- erasing;
              e.compile_time <- compile_time)
            (fun () ->
              let field =
                { Parse.first = token; last = projection_last; form = Ident }
              in
              let term, type_ =
                Arguments.select_postfix_projection rules e ctx field
                  projection_candidates projection_receiver type_
              in
              let term =
                if projection_checked then
                  Heads.check_application ~check:rules.check_argument
                    ~apply:rules.apply_arguments e ctx token term type_ []
                    obligation.constructor_type
                else (
                  Session.unify e ctx token type_ obligation.constructor_type;
                  term)
              in
              Term.set_origin e.core token;
              match
                Unify.equate e.core ctx.Context.level
                  obligation.constructor_placeholder (Session.eval e ctx term)
              with
              | () -> true
              | exception Term.Mismatch ->
                  Session.fail e token
                    "projection conflicts with the expected result"))
  | Session.Bare_constructor _ | Session.Written_constructor _ ->
      resolve_written_constructor rules e obligation

(* Check a postponed record expression once its type is a record. *)
and resolve_record rules e obligation
    ({
       Session.record;
       record_base;
       record_scope;
       record_fixities;
       record_notations;
       record_erasing;
       record_compile_time;
       record_instances;
     } :
      Session.postponed_record) =
  let ctx = obligation.Session.constructor_ctx in
  match Eval.force e.Session.core obligation.constructor_type with
  | Term.VFlex _ | Term.VBlocked _ -> false
  | expected -> (
      let scope, fixities, notations, erasing =
        (e.scope, e.fixities, e.field_notations, e.erasing)
      in
      let compile_time, instances = (e.compile_time, e.scoped_instances) in
      e.scope <- record_scope;
      e.fixities <- record_fixities;
      e.field_notations <- record_notations;
      e.erasing <- record_erasing;
      e.compile_time <- record_compile_time;
      e.scoped_instances <- record_instances;
      let term =
        Fun.protect
          ~finally:(fun () ->
            e.scope <- scope;
            e.fixities <- fixities;
            e.field_notations <- notations;
            e.erasing <- erasing;
            e.compile_time <- compile_time;
            e.scoped_instances <- instances)
          (fun () ->
            match (record.form, record_base) with
            | Parse.Record_update (_, fields), Some base ->
                update_record rules e ctx record fields base expected
            | Parse.Record_expr fields, None ->
                construct_record rules e ctx record fields [] expected
            | Parse.Record_from_modules (fields, modules), None ->
                construct_record rules e ctx record fields modules expected
            | _ -> raise (Term.Internal "postponed record"))
      in
      Term.set_origin e.core obligation.constructor_token;
      match
        Unify.equate e.core ctx.Context.level obligation.constructor_placeholder
          (Session.eval e ctx term)
      with
      | () -> true
      | exception Term.Mismatch ->
          Session.fail e record.first
            "record conflicts with the expected result")

and resolve_written_constructor (rules : Expression_context.checker) e
    obligation =
  let module SynonymTerms = Synonym_terms in
  let module InferenceIds = Term.Inference_ids in
  let ctx = obligation.Session.constructor_ctx in
  let token = obligation.constructor_token in
  match
    Heads.constructor_result_head e ctx.Context.level
      obligation.constructor_type
  with
  | None -> false
  | Some _ -> (
      let check use arguments =
        Heads.check_constructor ~apply:rules.apply_arguments
          ~check:rules.check_argument e ctx token ~use
          obligation.constructor_candidates arguments
          obligation.constructor_type
      in
      let term =
        match obligation.constructor_operands with
        | Session.Postponed_lambda _ | Session.Postponed_record _
        | Session.Postponed_projection _ ->
            raise (Term.Internal "postponed lambda or record")
        | Session.Bare_constructor use -> check use []
        | Session.Written_constructor
            {
              head;
              trial_candidates = _;
              operands;
              operand_scope;
              operand_fixities;
              operand_notations;
              operand_erasing;
              operand_compile_time;
              operand_instances;
            } ->
            let arguments =
              List.map
                (fun operand ->
                  {
                    Operators.arg_visibility =
                      operand.Session.constructor_visibility;
                    arg_name = operand.constructor_name;
                    arg_tree = operand.constructor_tree;
                    arg_binders = operand.constructor_binders;
                    arg_checker = None;
                  })
                operands
            in
            let scope, fixities, notations, erasing, compile_time, instances =
              ( e.Session.scope,
                e.fixities,
                e.field_notations,
                e.erasing,
                e.compile_time,
                e.scoped_instances )
            in
            e.scoped_instances <- operand_instances;
            e.scope <- operand_scope;
            e.fixities <- operand_fixities;
            e.field_notations <- operand_notations;
            e.erasing <- operand_erasing;
            e.compile_time <- operand_compile_time;
            Fun.protect
              (fun () ->
                match head with
                | Session.Direct_constructor use -> check use arguments
                | Session.Synonym_constructor (reference, synonym, tree) ->
                    SynonymTerms.check_synonym ~apply:rules.apply_arguments
                      ~check:rules.check_argument ~path_boundary e ctx tree
                      ~reference synonym arguments obligation.constructor_type)
              ~finally:(fun () ->
                e.scope <- scope;
                e.fixities <- fixities;
                e.field_notations <- notations;
                e.erasing <- erasing;
                e.compile_time <- compile_time;
                e.scoped_instances <- instances)
      in
      Term.set_origin e.core token;
      let core = e.core and placeholder = obligation.constructor_placeholder in
      (* Repeated uses of a lifted let can unfold to an exponentially larger
         constructor tree during solution readback. Preserve checked calls
         for this assignment, with no marks authorizing argument inference.
         A failed or postponed trial restores the ordinary comparison. *)
      let retain_let_calls () =
        let marks = Interface.inference_marks e.session.view in
        let remaining = ref 64 in
        let rec uses_let = function
          | Term.Def id -> Session.Ids.mem e.session.let_values id
          | Term.App (head, argument) when !remaining > 0 ->
              decr remaining;
              uses_let argument || uses_let head
          | _ -> false
        in
        core.call_inference = Term.Unique
        && InferenceIds.is_empty marks
        && core.operand_capture = None
        && core.faces.path < 0
        && (not (Eval.rewriting_active core))
        && (not (Term.meta_solved core obligation.constructor_meta))
        && Session.Ids.length e.session.let_values > 0
        && uses_let term
        &&
        (core.call_inference <- Term.Marked marks;
         Fun.protect
           ~finally:(fun () -> core.call_inference <- Term.Unique)
           (fun () ->
             Unify.try_equate core ctx.level placeholder
               (Session.eval e ctx term)))
      in
      match
        if not (retain_let_calls ()) then
          Unify.equate core ctx.level placeholder (Session.eval e ctx term)
      with
      | () -> true
      | exception Term.Mismatch ->
          Session.fail e token "constructor conflicts with the expected result")

let force_lambda (rules : Expression_context.checker) e obligation =
  ignore (resolve_lambda rules ~force:true e obligation)
