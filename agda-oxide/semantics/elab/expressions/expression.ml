let face_clause, check_kan_application, path_boundary =
  Expression_systems.(face_clause, check_kan_application, path_boundary)

(* A reflected lambda without a usable target still needs an ordinary
   function type with a domain and codomain in their own contexts. *)
let open_lambda_type e ctx token (binder : Term.binder) =
  let type_in inner =
    Metas.typed_meta e inner token
      (Term.VSort (Sizes.open_sort e (Metas.fresh_universe_level e inner)))
  in
  let domain = type_in ctx in
  let inner =
    Session.bind e ctx binder.Term.name binder (Session.eval e ctx domain)
  in
  Session.eval e ctx (Term.Pi (binder, domain, type_in inner))

let postpone_lambda, waits_for_telescope, predicate_section =
  Expression_waiting.(postpone_lambda, waits_for_telescope, predicate_section)

let do_statements, generated, waits_for_empty_domain, waits_for_lambda_domain =
  Expression_context.
    (do_statements, generated, waits_for_empty_domain, waits_for_lambda_domain)

let waits_for_instance, html_hint, waits_for_domain =
  Expression_waiting.(waits_for_instance, html_hint, waits_for_domain)

let leading_variable = Expression_systems.leading_variable

(* An editor check leaves an unsolved goal of the root module open: a frozen
   metavariable of the expected type, which no equation solves and which is
   not reported as unsolved. Any other check fails at the goal. *)
let interaction_point e ctx (expr : Parse.expr) (goal : Session.goal) =
  match e.Session.hooks.interact with
  | None -> Session.fail e expr.first "unsolved goal"
  | Some (interaction : Session.interaction) ->
      let term = Metas.typed_meta e ctx expr.first goal.goal_type in
      (match Session.eval e ctx term with
      | Term.VFlex (meta, _) ->
          Term.freeze_meta e.core meta;
          interaction.goal goal expr meta
      | _ -> ());
      term

let rec rules : Expression_context.checker =
  {
    check;
    infer;
    check_tree;
    infer_tree;
    check_argument;
    apply_arguments;
    check_record_member;
  }

and check e ctx (expr : Parse.expr) expected =
  let module Binders = Expression_binders in
  let module Systems = Expression_systems in
  let module Records = Expression_records in
  Term.tick e.Session.core;
  Term.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> (
      match e.hooks.interact with
      | Some interaction when interaction.probe_token = expr.first ->
          let term = check e ctx inner expected in
          interaction.probe
            {
              Session.goal_core = e.core;
              goal_ctx = ctx;
              goal_type = expected;
              goal_scope = e.scope;
            }
            term;
          term
      | Some _ | None -> check e ctx inner expected)
  | Parse.Idiom alternatives ->
      check_tree e ctx (Operators.idiom e ctx expr alternatives) expected
  | Parse.Html root -> (
      try check_tree e ctx (Operators.html e ctx expr root) expected
      with Session.Error diagnostic ->
        raise (Session.Error (html_hint diagnostic)))
  | Parse.Do (statements, result) ->
      let statements = do_statements e ctx expr statements result in
      check_do e ctx expr statements result expected
  | Parse.Do_continuation (statements, result) ->
      check_do e ctx expr statements result expected
  | Parse.Lambda (bindings, _)
    when Options.cubical e.options <> `None
         &&
         match Eval.force e.core expected with
         | Term.VFlex (meta, spine) -> (
             match bindings with
             | { type_ = Some _; visibility = Explicit; pattern = None; _ } :: _
               when List.for_all
                      (function Term.EApp _ -> true | _ -> false)
                      spine ->
                 not (Expression_waiting.indexes_instance e meta)
             | _ -> true)
         | reduced ->
             (match expr.form with
             | Parse.Lambda
                 ( [
                     {
                       visibility = Explicit;
                       names = [ name ];
                       type_ = None;
                       pattern = None;
                       _;
                     };
                   ],
                   { form = Parse.Ident; _ } )
               when Lex.kind e.tokens name = Underscore ->
                 Expression_waiting.open_map e ctx reduced
             | Parse.Lambda
                 ( [
                     {
                       visibility = Explicit;
                       names = [ _ ];
                       type_ = None;
                       pattern = None;
                       _;
                     };
                   ],
                   {
                     form =
                       Parse.Raw_app
                         (_ :: { form = Parse.Ident; first; last } :: _ :: _);
                     _;
                   } )
               when first = last ->
                 Expression_waiting.open_map e ctx reduced
                 && Option.is_some
                      (Scope.find e.scope ("_" ^ Session.text e first ^ "_"))
             | _ -> false)
             || e.defer_local_types
                && Expression_records.open_pair_domains e ctx expr reduced
             || Expression_waiting.waits_for_endpoint e ctx expr reduced
             || waits_for_lambda_domain e ctx expr expected ->
      (* A later operand can determine whether the binder belongs to
         a path or an ordinary function. *)
      postpone_lambda e ctx expr expected
  | Parse.Lambda
      ({ pattern = Some _; visibility = Explicit; type_ = None; _ } :: _, _)
    when e.defer_local_types && e.compile_time > 0
         && Options.cubical e.options <> `None
         && waits_for_telescope e ctx expected ->
      (* An erased local operand can be quoted by a declaration whose
         signature is determined by its use. Splitting on a pair too
         early can tie the result family to the input projections. *)
      postpone_lambda e ctx expr expected
  | Parse.Lambda
      ({ pattern = Some _; visibility = Explicit; type_ = None; _ } :: _, _)
    when Expression_waiting.waits_for_record_domain e expected ->
      postpone_lambda e ctx expr expected
  | Parse.Lambda _ when waits_for_instance e expected ->
      postpone_lambda e ctx expr expected
  | Parse.Lambda (bindings, body) ->
      Binders.check_lambda rules e ctx expr.first
        (Operators.lambda_names e bindings)
        body expected
  | Parse.Ext_lambda (Some _, _) when e.compile_time = 0 ->
      Session.fail e expr.first
        "[LambdaIsErased] Erased pattern-matching lambdas may only be used in \
         erased contexts"
  | Parse.Ext_lambda (_, clauses) when List.for_all face_clause clauses ->
      Systems.check_system ~check e ctx expr.first clauses expected
  | Parse.Ext_lambda (_, clauses) when leading_variable e clauses <> None -> (
      match Eval.force e.core expected with
      | Term.VFlex _ -> postpone_lambda e ctx expr expected
      | _ ->
          Systems.check_variable_then_system ~check e ctx expr clauses expected)
  | Parse.Ext_lambda (_, clauses) when waits_for_domain e ctx clauses expected
    ->
      postpone_lambda e ctx expr expected
  | Parse.Absurd_lambda visibility
    when waits_for_empty_domain e ctx
           (Operators.visibility_of visibility)
           expected ->
      postpone_lambda e ctx expr expected
  | Parse.Absurd_lambda _ | Parse.Ext_lambda _ ->
      (* Compile written hidden patterns before inserting any omitted ones. *)
      e.hooks.extended_lambda e ctx expr expected
  | Parse.Question -> (
      (* A goal is never success by itself. A solver may propose a term; it
         is accepted only after the kernel checker confirms its type. *)
      let goal =
        {
          Session.goal_core = e.core;
          goal_ctx = ctx;
          goal_type = expected;
          goal_scope = e.scope;
        }
      in
      match e.hooks.solve with
      | None -> interaction_point e ctx expr goal
      | Some solve -> (
          match solve goal expr with
          | Some term when Kernel.verify e ctx term expected -> term
          | _ -> interaction_point e ctx expr goal))
  | Parse.Let (declarations, body) -> (
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, closure)
        when binder.visibility = Term.Instance
             || binder.visibility = Term.Implicit
                && List.exists
                     (fun (d : Parse.declaration) ->
                       Term.tick e.core;
                       match d.decl with
                       | Clause { lhs = { form = Record_expr _; _ }; _ } -> true
                       | _ -> false)
                     declarations ->
          (* The right-hand sides of the let can already need instance
             evidence. A record pattern also needs any hidden parameter
             shared by the record and its projections. *)
          let inner = Session.bind e ctx "" binder domain in
          Term.Lam
            ( binder,
              check e inner expr
                (Eval.instantiate e.core closure
                   (Term.VRigid (ctx.Context.level, []))) )
      | _ ->
          fst
            (e.hooks.local_block_term e ctx declarations (fun ctx ->
                 (check e ctx body expected, expected))))
  | Parse.Generated key -> generated e key ctx expected
  | Parse.Underscore when e.erasing <> 0 ->
      (* Keep the whole evidence goal visible to conversion. An inserted
         hidden lambda would conceal its metavariable under the erased head. *)
      let meta = Term.meta_count e.core in
      let term = Metas.typed_meta e ctx expr.first expected in
      Term.mark_irrelevant_goal e.core meta;
      term
  | _ -> (
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, closure)
        when binder.visibility <> Term.Explicit ->
          let inner = Session.bind e ctx "" binder domain in
          Term.Lam
            ( binder,
              check e inner expr
                (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))
            )
      | reduced -> (
          match expr.form with
          | Parse.Underscore -> Metas.typed_meta e ctx expr.first reduced
          | Parse.Record_expr fields ->
              Records.record_expression rules e ctx expr fields [] reduced
          | Parse.Record_from_modules (fields, modules) ->
              Records.record_expression rules e ctx expr fields modules reduced
          | Parse.Record_update (original, fields) ->
              Records.check_record_update rules e ctx expr original fields
                reduced
          | Parse.Raw_app _
            when Expression_waiting.waits_for_hidden_head e ctx expr ->
              postpone_lambda e ctx expr reduced
          | Parse.Ident | Parse.Raw_app _ -> (
              let tree = Operators.tree_of e ctx expr in
              let family = Heads.comparison_family e expected reduced in
              match tree with
              | Mixfix.Section
                  (((Mixfix.Before | Mixfix.After) as side), name, origin, args)
                when Options.cubical e.options <> `None
                     && Expression_trees.waits_for_section
                          ~leading:(side = Mixfix.Before) e ctx name origin args
                          reduced
                     && not (predicate_section e ctx side reduced) ->
                  postpone_lambda e ctx expr family
              | _ -> check_tree e ctx tree family)
          | _ ->
              let term, inferred = infer e ctx expr in
              Heads.check_implicit e ctx expr.first term inferred reduced))

and infer ?(defer_constructor = false) e ctx (expr : Parse.expr) =
  let module Binders = Expression_binders in
  let module Records = Expression_records in
  Term.tick e.Session.core;
  Term.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> (
      match e.hooks.interact with
      | Some interaction when interaction.probe_token = expr.first ->
          let term, type_ = infer ~defer_constructor e ctx inner in
          interaction.probe
            {
              Session.goal_core = e.core;
              goal_ctx = ctx;
              goal_type = type_;
              goal_scope = e.scope;
            }
            term;
          (term, type_)
      | Some _ | None -> infer ~defer_constructor e ctx inner)
  | Parse.Idiom alternatives ->
      infer_tree e ctx (Operators.idiom e ctx expr alternatives)
  | Parse.Html root -> infer_tree e ctx (Operators.html e ctx expr root)
  | Parse.Do (statements, result) ->
      let statements = do_statements e ctx expr statements result in
      infer_do e ctx expr statements result
  | Parse.Do_continuation (statements, result) ->
      infer_do e ctx expr statements result
  | Parse.Ident | Parse.Raw_app _ ->
      infer_tree ~defer_constructor e ctx (Operators.tree_of e ctx expr)
  | Parse.Literal -> (
      let kind = Lex.kind e.tokens expr.first in
      match kind with
      | Lex.Decimal | Lex.Natural | Lex.Negative -> (
          match Session.builtin e "NATURAL" with
          | Some nat ->
              Session.note_literal e ~first:expr.first ~last:expr.first
                "NATURAL" nat;
              let magnitude = Operators.nat_literal e expr.first in
              let negative =
                kind = Lex.Negative && not (Term.natural_zero magnitude)
              in
              let converter =
                if negative then Interface.From_neg else Interface.From_nat
              in
              literal_application e ctx expr converter (Term.Lit magnitude)
                (Term.VDef (nat, []))
          | None ->
              Session.fail e expr.first
                "natural literals need the NATURAL builtin (Agda.Builtin.Nat)")
      | Lex.String | Lex.Character | Lex.Markup_text -> (
          match Lex.literal e.tokens expr.first with
          | Error message -> Session.fail e expr.first message
          | Ok decoded -> (
              let name, term =
                match decoded with
                | Lex.Text bytes -> ("STRING", Term.text bytes)
                | Lex.Scalar scalar ->
                    if scalar >= 0xd800 && scalar <= 0xdfff then
                      Session.fail e expr.first
                        "a character literal cannot be a surrogate";
                    ("CHAR", Term.Character scalar)
              in
              match Session.builtin e name with
              | Some id ->
                  Session.note_literal e ~first:expr.first ~last:expr.first name
                    id;
                  if name = "STRING" then
                    literal_application e ctx expr Interface.From_string
                      (Term.Lit term)
                      (Term.VDef (id, []))
                  else (Term.Lit term, Term.VDef (id, []))
              | None ->
                  Session.fail e expr.first
                    ("this literal needs the " ^ name ^ " builtin")))
      | _ -> raise (Term.Internal "literal token"))
  | Parse.Pi _ | Parse.Arrow _ ->
      let term, sort = Binders.check_type rules e ctx expr in
      (term, Term.VSort sort)
  | Parse.Erased_arrow _ ->
      let term, sort = Binders.check_type rules e ctx expr in
      (term, Term.VSort sort)
  | Parse.Underscore ->
      (* The type of an underscore is unknown too, but the two stay linked:
         the type of its solution determines it. *)
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (Metas.typed_meta e ctx expr.first type_, type_)
  | Parse.Lambda (bindings, body) ->
      Binders.infer_lambda rules e ctx expr.first
        (Operators.lambda_names e bindings)
        body
  | Parse.Let (declarations, body) ->
      e.hooks.local_block_term e ctx declarations (fun ctx -> infer e ctx body)
  | Parse.Question when Option.is_none e.hooks.interact ->
      Session.fail e expr.first "unsolved goal"
  | Parse.Question ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      let goal =
        {
          Session.goal_core = e.core;
          goal_ctx = ctx;
          goal_type = type_;
          goal_scope = e.scope;
        }
      in
      (interaction_point e ctx expr goal, type_)
  | Parse.Absurd_lambda _ ->
      Session.fail e expr.first
        "a pattern-matching lambda needs an expected type"
  | Parse.Ext_lambda _ ->
      (* As Agda's [inferExpr], a lambda with clauses is checked against a
         new type metavariable. It waits until a use fixes that type. *)
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (check e ctx expr type_, type_)
  | Parse.Record_expr fields ->
      Records.infer_record_expression rules e ctx expr fields []
  | Parse.Record_from_modules (fields, modules) ->
      Records.infer_record_expression rules e ctx expr fields modules
  | Parse.Record_update (original, fields) ->
      Records.infer_record_update rules e ctx expr original fields
  | Parse.Braces _ | Parse.Double_braces _ | Parse.Named _ ->
      Session.fail e expr.first "a hidden argument is not expected here"
  | Parse.Dot _ | Parse.As _ | Parse.Absurd | Parse.Ellipsis ->
      Session.fail e expr.first "this pattern syntax is not an expression"
  | Parse.Equal _ -> Session.unsupported e expr.first "cubical face constraints"
  | Parse.Quote -> Session.unsupported e expr.first "reflection"
  | Parse.Float -> (
      match Session.builtin e "FLOAT" with
      | None ->
          Session.fail e expr.first
            "a floating-point literal needs the FLOAT builtin"
      | Some id -> (
          Session.note_literal e ~first:expr.first ~last:expr.last "FLOAT" id;
          let first = Lex.token e.tokens expr.first
          and last = Lex.token e.tokens expr.last in
          let length = last.#start + last.#length - first.#start in
          if length > 4096 then raise (Term.Resource_exhausted Term.Literal);
          Term.charge e.core length;
          let spelling = Parse.name_text e.tokens expr in
          match float_of_string_opt spelling with
          | Some value -> (Term.Lit (Term.Float value), Term.VDef (id, []))
          | None -> Session.fail e expr.first "invalid floating-point literal"))
  | Parse.Generated key ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (generated e key ctx type_, type_)

and literal_application e ctx (expr : Parse.expr) converter raw type_ =
  let id = Session.literal_converter e converter in
  if id >= 0 then
    let head, converter_type = Heads.global_reference e ctx id 0 in
    let tree = Mixfix.Leaf expr in
    let argument =
      {
        (Operators.argument_of e tree) with
        Operators.arg_checker =
          Some
            (fun ctx expected ->
              Session.unify e ctx expr.first type_ expected;
              raw);
      }
    in
    apply_arguments e ctx expr.first head converter_type [ argument ]
  else if converter = Interface.From_neg then
    Session.fail e expr.first "negative literals need the FROMNEG builtin"
  else (raw, type_)

and infer_do e ctx (origin : Parse.expr) statements result =
  match (statements, result) with
  | [], Parse.Do_result value -> infer e ctx value
  | Parse.Do_let (_, declarations) :: rest, _ ->
      e.Session.hooks.local_block_term e ctx declarations (fun ctx ->
          infer_do e ctx origin rest result)
  | _ -> (
      match do_step e ctx origin statements result with
      | Heads.Head_term (term, type_), arguments ->
          apply_arguments e ctx origin.first term type_ arguments
      | head, arguments ->
          (* A constructor bind takes its type from the expected one. *)
          let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
          let term = do_constructor e ctx origin head arguments type_ in
          (term, type_))

and check_do e ctx (origin : Parse.expr) statements result expected =
  match (statements, result) with
  | [], Parse.Do_result value -> check e ctx value expected
  | Parse.Do_let (_, declarations) :: rest, _ ->
      fst
        (e.Session.hooks.local_block_term e ctx declarations (fun ctx ->
             (check_do e ctx origin rest result expected, expected)))
  | _ -> (
      Term.tick e.core;
      Term.set_origin e.core origin.first;
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, closure)
        when binder.Term.visibility <> Term.Explicit ->
          let inner = Session.bind e ctx "" binder domain in
          Term.Lam
            ( binder,
              check_do e inner origin statements result
                (Eval.instantiate e.core closure
                   (Term.VRigid (ctx.Context.level, []))) )
      | expected -> (
          match do_step e ctx origin statements result with
          | Heads.Head_term (term, type_), arguments ->
              Heads.check_application ~check:check_argument
                ~apply:apply_arguments e ctx origin.first term type_ arguments
                expected
          | head, arguments ->
              do_constructor e ctx origin head arguments expected))

(* As Agda, [_>>=_] and [_>>_] in a do block can be constructors. *)
and do_constructor e ctx (origin : Parse.expr) head arguments expected =
  match head with
  | Heads.Head_constructors (ids, reference) ->
      Heads.check_constructor ~apply:apply_arguments ~check:check_argument e ctx
        origin.first ~use:(Session.Written_use reference) ids arguments expected
  | _ ->
      Session.unsupported e origin.first
        "do notation whose operator is neither a function nor a constructor"

and do_step e ctx (origin : Parse.expr) statements result =
  let module Binders = Expression_binders in
  (* Parenthesized operands preserve the block's grouping and prevent an
     operand from becoming an implicit argument or a postfix projection. *)
  let parenthesize (expr : Parse.expr) = { expr with form = Paren expr } in
  let explicit ?(arg_binders = []) (expr : Parse.expr) arg_checker =
    {
      Operators.arg_visibility = Term.Explicit;
      arg_name = None;
      arg_tree = Mixfix.Leaf (parenthesize expr);
      arg_binders;
      arg_checker;
    }
  in
  let result_value = function
    | Parse.Do_result value | Parse.Do_absurd { value; _ } -> value
  in
  let last = (result_value result).last in
  let continued rest : Parse.expr =
    match (rest, result) with
    | [], Parse.Do_result value -> value
    | [], Parse.Do_absurd { pattern; _ } ->
        { first = pattern.first; last; form = Do_continuation (rest, result) }
    | statement :: _, _ ->
        let first =
          match statement with
          | Parse.Do_then value -> value.first
          | Parse.Do_let (token, _) -> token
          | Parse.Do_bind { name; _ } -> name
          | Parse.Do_match { pattern; _ } -> pattern.first
        in
        { first; last; form = Do_continuation (rest, result) }
  in
  let matching rest (pattern : Parse.expr) alternatives =
    let clauses : Parse.lam_clause list =
      {
        patterns = [ pattern ];
        body = Some (continued rest);
        local_where = None;
      }
      :: alternatives
    in
    let clauses =
      List.map
        (fun (clause : Parse.lam_clause) ->
          { clause with patterns = List.map parenthesize clause.patterns })
        clauses
    in
    let lambda : Parse.expr =
      { first = pattern.first; last; form = Ext_lambda (None, clauses) }
    in
    explicit lambda None
  in
  let name, token, value, continuation =
    match (statements, result) with
    | [], Parse.Do_absurd { pattern; arrow; value } ->
        let lambda = { pattern with form = Parse.Absurd_lambda Explicit } in
        ("_>>=_", arrow, value, explicit lambda None)
    | [], Parse.Do_result _ | Parse.Do_let _ :: _, _ ->
        raise (Term.Internal "a do step must be an operator application")
    | Parse.Do_then value :: rest, _ ->
        ("_>>_", value.first, value, explicit (continued rest) None)
    | Parse.Do_bind { name; arrow; value } :: rest, _ ->
        let spelling = Operators.binder_spelling e name in
        let binder : Parse.expr = { first = name; last = name; form = Ident } in
        let continuation ctx expected =
          (* A bind can determine its argument type through the action's
             monad instance. Retry those equations before the local enters
             candidate collection with an unknown set of instance fields. *)
          (if e.instance_obligations <> [] && Term.postponed e.core <> [] then
             match Eval.force e.core expected with
             | Term.VPi (_, domain, _) -> (
                 match Eval.force e.core domain with
                 | Term.VFlex _ | Term.VBlocked _ ->
                     Metas.settle_pending ~defer:true e
                 | _ -> ())
             | _ -> ());
          let names =
            [ (name, spelling, Term.Explicit, None, false, None, None, None) ]
          in
          let check_rest ctx expected =
            check_do e ctx origin rest result expected
          in
          Binders.check_lambda rules ~continuation:check_rest e ctx name names
            (result_value result) expected
        in
        ( "_>>=_",
          arrow,
          value,
          explicit ~arg_binders:[ binder ] binder (Some continuation) )
    | Parse.Do_match { pattern; arrow; value; alternatives } :: rest, _ ->
        ("_>>=_", arrow, value, matching rest pattern alternatives)
  in
  match Heads.head_of_name e ctx token name with
  | (Heads.Head_term _ | Heads.Head_constructors _) as head ->
      (head, [ explicit value None; continuation ])
  | _ ->
      Session.unsupported e token
        "do notation whose operator is neither a function nor a constructor"

and check_tree ?as_operand e ctx tree expected =
  Expression_trees.check_tree rules ?as_operand e ctx tree expected

and infer_tree ?defer_constructor e ctx tree =
  Expression_trees.infer_tree rules ?defer_constructor e ctx tree

and check_argument e ctx argument expected =
  Expression_arguments.check_argument rules e ctx argument expected

and apply_arguments e ctx token term type_ arguments =
  Expression_arguments.apply_arguments rules e ctx token term type_ arguments

and check_record_member e ctx token member expected =
  Expression_records.check_record_member rules e ctx token member expected

let annotation_type e ctx annotation =
  Expression_binders.annotation_type rules e ctx annotation

let check_type e ctx expr = Expression_binders.check_type rules e ctx expr

let parameter_instance_domain e ctx annotation domain =
  Expression_binders.instance_domain ~parameter:true e ctx annotation domain

let infer_lambda ?shared e ctx token names body =
  Expression_binders.infer_lambda rules ?shared e ctx token names body

let resolve_constructor e obligation =
  Expression_records.resolve_constructor rules e obligation

let force_lambda e obligation =
  Expression_records.force_lambda rules e obligation

(* A bare alias with a missing signature can bind the complete telescope
   of its source. Inserting hidden arguments first would leave their
   carriers undetermined. The ordinary clause check still follows. *)
let infer_alias_type (e : Session.state) ctx (rhs : Parse.expr) target =
  match Session.find_entity e rhs with
  | Some (Session.Global { id; _ })
    when not (Session.Ids.mem e.session.macros id) -> (
      let _, type_ = infer e ctx rhs in
      match Eval.force e.core type_ with
      | Term.VPi ({ visibility = Term.Implicit | Term.Instance; _ }, _, _) ->
          Session.unify e ctx rhs.first type_ target
      | _ -> ())
  | _ -> ()

(* With an omitted signature, a local alias of a projected function
   keeps its entire telescope. Inserting hidden arguments can leave
   unsolvable holes when the result does not mention the arguments. *)
let check_clause_body (e : Session.state) ctx (p : Session.problem)
    (node : Session.node) (rhs : Parse.expr) =
  match rhs.form with
  | Parse.Raw_app
      [
        ({ form = Parse.Ident; _ } as field);
        ({ form = Parse.Ident; _ } as receiver);
      ]
    when e.deferred <> [] && (not e.shadowing) && node.patterns = []
         && node.withs = [] && node.rewrites = [] && node.using_ = []
         && node.where_ = None && p.boundaries = [] && ctx.Context.level > 0
    -> (
      match Eval.force e.core p.target with
      | Term.VFlex (m, _)
        when List.exists
               (fun (owner, start, limit) ->
                 owner = p.owner && start <= m && m < limit)
               e.deferred
             && Context.lookup ctx (Session.text e receiver.first) >= 0
             && Option.is_some (Session.field_of e ctx field) ->
          let term, type_ = infer e ctx rhs in
          Session.unify e ctx rhs.first type_ p.target;
          term
      | _ -> check e ctx rhs p.target)
  | _ -> check e ctx rhs p.target
