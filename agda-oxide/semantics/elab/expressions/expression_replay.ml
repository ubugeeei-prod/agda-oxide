(* Operands that waited for their type: whether each still waits, and its check
   in the lexical state it is written in once it does not. *)

let waits_for_empty_domain, waits_for_lambda_domain =
  Lambda_waits.(waits_for_empty_domain, waits_for_lambda_domain)

let waits_for_instance = Expression_waiting.waits_for_instance

let waits_for_telescope, waits_for_domain =
  Clause_waits.(waits_for_telescope, waits_for_domain)

let leading_variable = Expression_systems.leading_variable
let is_flexible = Lambda_waits.is_flexible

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

(* {1 What a lambda waits for} *)

(* Whether the operand saved with a lambda has an unknown goal or field. *)
let operand_waits e ctx = function
  | Some (_, _, (Term.VFlex _ as goal)) -> is_flexible e goal
  | Some (_, Term.App (Term.Con _, argument), _) ->
      is_flexible e (Session.eval e ctx argument)
  | _ -> false

(* Whether the form of a postponed lambda needs a better known type.
   Other terms are postponed for reasons of their own. *)
let form_waits (e : Session.state) ctx (lambda : Parse.expr) tree expected =
  let cubical = Options.cubical e.options <> `None in
  match lambda.form with
  | Parse.Absurd_lambda visibility ->
      waits_for_empty_domain e ctx (Operators.visibility_of visibility) expected
  | Parse.Lambda _ when waits_for_instance e expected -> true
  | Parse.Lambda ({ pattern = Some pattern; _ } :: _, _) ->
      Expression_waiting.waits_for_record_domain e ctx pattern expected
      || waits_for_telescope e ctx expected
      || (cubical && waits_for_lambda_domain e ctx lambda expected)
  | Parse.Lambda _
    when Lambda_waits.waits_for_second_binder e ctx lambda expected ->
      true
  | Parse.Lambda _ when cubical ->
      open_pair_domains e ctx lambda expected
      || waits_for_lambda_domain e ctx lambda expected
  | Parse.Ident when Option.is_none tree -> is_flexible e expected
  | Parse.Raw_app _ | Parse.Ident ->
      let operand_waits tree =
        Option.is_some (Heads.pending_macro e ctx tree expected)
        || Expression_waiting.waits_for_variable_type e ctx tree
        || Expression_waiting.waits_for_map e ctx expected
      in
      let is_section () =
        match
          match tree with
          | Some tree -> tree
          | None -> Operators.tree_of e ctx lambda
        with
        | Mixfix.Section _ -> true
        | _ -> false
      in
      Option.fold ~none:false ~some:operand_waits tree
      || Expression_waiting.waits_for_hidden_head e ctx lambda
      || is_section ()
         && Lambda_waits.waits_for_section ~leading:true e expected
  | Parse.Ext_lambda (_, clauses) -> waits_for_domain e ctx clauses expected
  | _ -> waits_for_domain e ctx [] expected

(* Whether the clauses split a face, whose carrier must be known. *)
let is_system e (lambda : Parse.expr) =
  match lambda.form with
  | Parse.Ext_lambda (_, clauses) -> leading_variable e clauses <> None
  | _ -> false

let needs_carrier (lambda : Parse.expr) =
  match lambda.form with
  (* A typed binder rules out a path lambda. Once the other
     operands have had their turn, use its annotation to infer
     the function type before splitting a path clause. *)
  | Parse.Lambda
      ({ visibility = Explicit; type_ = Some _; pattern = None; _ } :: _, _) ->
      false
  | Parse.Lambda _ -> true
  | _ -> false

(* {1 Lambdas} *)

let check_lambda (rules : Expression_context.checker) (e : Session.state) ctx
    (lambda : Parse.expr) tree expected =
  match lambda.form with
  | Parse.Ext_lambda (_, clauses) when is_system e lambda ->
      Expression_systems.check_variable_then_system ~check:rules.check e ctx
        lambda clauses expected
  | Parse.Lambda (bindings, body) ->
      Expression_lambdas.check rules e ctx lambda.first
        (Operators.lambda_names e bindings)
        body expected
  | Parse.Raw_app _ | Parse.Ident ->
      (* Replay the original section directly, including
         when a forced retry still has a flexible domain. *)
      let tree =
        match tree with
        | Some tree -> tree
        | None -> Operators.tree_of e ctx lambda
      in
      rules.check_tree e ctx tree expected
  | _ -> e.hooks.extended_lambda e ctx lambda expected

(* A nested split can refine a variable in an earlier index.
   The helper captures the whole context, but the placeholder
   takes only accessible slots. Read the captures in the final
   branch context before solving the placeholder. *)
let lambda_value (e : Session.state) ctx (lambda : Parse.expr) term =
  let value = Session.eval e ctx term in
  match lambda.form with
  | Parse.Ext_lambda _ when List.exists not ctx.Context.bound ->
      Context.refresh e.core ctx value
  | _ -> value

(* Give the placeholder of an obligation its checked value. *)
let solve_placeholder (e : Session.state) obligation value ~token ~conflict =
  match
    Unify.equate e.core obligation.Session.constructor_ctx.level
      obligation.constructor_placeholder value
  with
  | () -> ()
  | exception Term.Mismatch -> Session.fail e token conflict

(* Whether the lambda still waits, in the lexical state it is written in. *)
let lambda_waits (e : Session.state) ctx (lambda : Parse.expr) tree operand
    expected =
  operand_waits e ctx operand
  || form_waits e ctx lambda tree expected
  || ((is_system e lambda || needs_carrier lambda) && is_flexible e expected)

(* Check a postponed lambda once its domain is known, or, with [force],
   as it stands. *)
let resolve_lambda rules ~force (e : Session.state) obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda { lambda; lambda_tree; lambda_in; lambda_operand }
    ->
      let ctx = obligation.constructor_ctx in
      let expected = obligation.constructor_type in
      let outer = Session.lexical_state e in
      let operand_goal = e.operand_goal in
      let restore () =
        Session.set_lexical_state e outer;
        e.operand_goal <- operand_goal
      in
      (* What it waits for can be an instance found since. *)
      Session.set_lexical_state e
        { lambda_in with lexical_instances = outer.lexical_instances };
      Option.iter (fun goal -> e.operand_goal <- Some goal) lambda_operand;
      if
        (not force)
        && lambda_waits e ctx lambda lambda_tree lambda_operand expected
      then (
        restore ();
        false)
      else (
        (* It belongs to the declaration being finished, which settles
           what the lambda leaves, including the equations it waited on.
           A section can outlive a let with anonymous instances. Resolve
           it in the same instance scope as its other operands. *)
        e.scoped_instances <- lambda_in.lexical_instances;
        e.nesting <- e.nesting + 1;
        let term =
          Fun.protect
            ~finally:(fun () ->
              e.nesting <- e.nesting - 1;
              restore ())
            (fun () -> check_lambda rules e ctx lambda lambda_tree expected)
        in
        let token = obligation.constructor_token in
        Term.set_origin e.core token;
        solve_placeholder e obligation ~token
          ~conflict:"lambda conflicts with the expected result"
          (lambda_value e ctx lambda term);
        true)
  | _ -> false

(* {1 Records and projections} *)

(* Check a postponed record expression once its type is a record. *)
let resolve_record rules (e : Session.state) obligation
    ({ record; record_base; record_in } : Session.postponed_record) =
  let module Records = Expression_records in
  let ctx = obligation.Session.constructor_ctx in
  match Eval.force e.core obligation.constructor_type with
  | Term.VFlex _ | Term.VBlocked _ -> false
  | expected ->
      let term =
        Session.in_lexical_state e record_in @@ fun () ->
        match (record.form, record_base) with
        | Parse.Record_update (_, fields), Some base ->
            Records.update_record rules e ctx record fields base expected
        | Parse.Record_expr fields, None ->
            Records.construct_record rules e ctx record fields [] expected
        | Parse.Record_from_modules (fields, modules), None ->
            Records.construct_record rules e ctx record fields modules expected
        | _ -> raise (Term.Internal "postponed record")
      in
      Term.set_origin e.core obligation.constructor_token;
      solve_placeholder e obligation (Session.eval e ctx term)
        ~token:record.first
        ~conflict:"record conflicts with the expected result";
      true

(* Select a postfix projection once the type of its receiver is known. *)
let resolve_projection (rules : Expression_context.checker) (e : Session.state)
    obligation
    ({
       projection_receiver;
       projection_receiver_type;
       projection_candidates;
       projection_last;
       projection_checked;
       projection_erasing;
       projection_compile_time;
     } :
      Session.postponed_projection) =
  Term.tick e.core;
  match Heads.force_indexed_type e projection_receiver_type with
  | Term.VFlex _ | Term.VBlocked _ -> false
  | type_ ->
      let ctx = obligation.Session.constructor_ctx in
      let token = obligation.constructor_token in
      let expected = obligation.constructor_type in
      let { Session.erasing; compile_time; _ } = e in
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
            Expression_arguments.select_postfix_projection rules e ctx field
              projection_candidates projection_receiver type_
          in
          let term =
            if projection_checked then
              Heads.check_application ~check:rules.check_argument
                ~apply:rules.apply_arguments e ctx token term type_ [] expected
            else (
              Session.unify e ctx token type_ expected;
              term)
          in
          Term.set_origin e.core token;
          solve_placeholder e obligation (Session.eval e ctx term) ~token
            ~conflict:"projection conflicts with the expected result");
      true

(* {1 Constructors} *)

let written_argument (operand : Session.constructor_operand) =
  {
    Operators.arg_visibility = operand.constructor_visibility;
    arg_name = operand.constructor_name;
    arg_tree = operand.constructor_tree;
    arg_binders = operand.constructor_binders;
    arg_checker = None;
  }

let check_constructor (rules : Expression_context.checker) e obligation =
  let ctx = obligation.Session.constructor_ctx in
  let expected = obligation.constructor_type in
  let check use arguments =
    Heads.check_constructor ~apply:rules.apply_arguments
      ~check:rules.check_argument e ctx obligation.constructor_token ~use
      obligation.constructor_candidates arguments expected
  in
  match obligation.constructor_operands with
  | Session.Bare_constructor use -> check use []
  | Session.Written_constructor
      { head; trial_candidates = _; operands; operands_in } -> (
      let arguments = List.map written_argument operands in
      Session.in_lexical_state e operands_in @@ fun () ->
      match head with
      | Session.Direct_constructor use -> check use arguments
      | Session.Synonym_constructor (reference, synonym, tree) ->
          Synonym_terms.check_synonym ~apply:rules.apply_arguments
            ~check:rules.check_argument
            ~path_boundary:Expression_boundaries.path_boundary e ctx tree
            ~reference synonym arguments expected)
  | Session.Postponed_lambda _ | Session.Postponed_record _
  | Session.Postponed_projection _ ->
      raise (Term.Internal "postponed lambda or record")

(* Whether the term calls a lifted let, looking at a bounded part of it. *)
let calls_let (session : Session.session) term =
  let remaining = ref 64 in
  let rec calls = function
    | Term.Def id -> Session.Ids.mem session.let_values id
    | Term.App (head, argument) when !remaining > 0 ->
        decr remaining;
        calls argument || calls head
    | _ -> false
  in
  Session.Ids.length session.let_values > 0 && calls term

(* Repeated uses of a lifted let can unfold to an exponentially larger
   constructor tree during solution readback. Preserve checked calls
   for this assignment, with no marks authorizing argument inference.
   A failed or postponed trial restores the ordinary comparison. *)
let solve_with_let_calls (e : Session.state) obligation term =
  let core = e.core in
  let marks = Interface.inference_marks e.session.view in
  core.call_inference = Term.Unique
  && Term.Inference_ids.is_empty marks
  && core.operand_capture = None
  && core.faces.path < 0
  && (not (Eval.rewriting_active core))
  && (not (Term.meta_solved core obligation.Session.constructor_meta))
  && calls_let e.session term
  &&
  (core.call_inference <- Term.Marked marks;
   Fun.protect
     ~finally:(fun () -> core.call_inference <- Term.Unique)
     (fun () ->
       let ctx = obligation.constructor_ctx in
       Unify.try_equate core ctx.level obligation.constructor_placeholder
         (Session.eval e ctx term)))

(* Check a constructor application once its type names a datatype. *)
let resolve_written_constructor rules (e : Session.state) obligation =
  let ctx = obligation.Session.constructor_ctx in
  let token = obligation.constructor_token in
  match
    Heads.constructor_result_head e ctx.Context.level
      obligation.constructor_type
  with
  | None -> false
  | Some _ -> (
      let term = check_constructor rules e obligation in
      Term.set_origin e.core token;
      let conflict = "constructor conflicts with the expected result" in
      match solve_with_let_calls e obligation term with
      | true -> true
      | false ->
          solve_placeholder e obligation (Session.eval e ctx term) ~token
            ~conflict;
          true
      | exception Term.Mismatch -> Session.fail e token conflict)

(* {1 Obligations} *)

(* Check what waits, if what it waits for is known by now. *)
let resolve_constructor (rules : Expression_context.checker) (e : Session.state)
    obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda _ -> resolve_lambda rules ~force:false e obligation
  | Session.Postponed_record record -> resolve_record rules e obligation record
  | Session.Postponed_projection projection ->
      resolve_projection rules e obligation projection
  | Session.Bare_constructor _ | Session.Written_constructor _ ->
      resolve_written_constructor rules e obligation

let force_lambda rules e obligation =
  ignore (resolve_lambda rules ~force:true e obligation)
