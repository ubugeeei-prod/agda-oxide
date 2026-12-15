let complete_empty_implicit, empty_implicit_operand, empty_implicit =
  Expression_context.
    (complete_empty_implicit, empty_implicit_operand, empty_implicit)

let rec head_of_tree (rules : Expression_context.checker) e ctx
    (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Section_operand (origin, level) ->
      (Heads.head_of_local e ctx origin.last (ctx.Context.level - level - 1), [])
  | Mixfix.Leaf atom when Option.is_some (Heads.macro_entity e ctx atom) ->
      let term, type_, rest = e.Session.hooks.macro e ctx atom [] None in
      (Heads.Head_term (term, type_), List.map (Operators.argument_of e) rest)
  | Mixfix.Leaf atom -> (
      match Heads.head_of_atom e ctx atom with
      | Some head -> (head, [])
      | None ->
          let term, type_ = rules.infer e ctx atom in
          (Heads.Head_term (term, type_), []))
  | Mixfix.Apply
      ( Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword),
        Mixfix.Leaf name :: arguments )
    when Session.text e keyword.first = "quote" ->
      let literal, type_ = Heads.name_literal e ctx keyword.first name in
      ( Heads.Head_term (Core.Lit literal, type_),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), quoted :: arguments)
    when Session.text e keyword.first = "quoteTerm" ->
      (* Agda infers the quoted term, then reflects it. *)
      let outer = e.Session.quoted_patterns in
      e.quoted_patterns <- Some (Session.Ids.create 4);
      let reflected, term_type =
        Fun.protect
          ~finally:(fun () -> e.quoted_patterns <- outer)
          (fun () ->
            let term, type_ = rules.infer_tree e ctx quoted in
            Quotation.quote_term e ctx keyword.first term type_)
      in
      ( Heads.Head_term (reflected, term_type),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), tactic :: arguments)
    when Session.text e keyword.first = "unquote" ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      let term = e.hooks.unquote e ctx keyword.first tactic type_ in
      ( Heads.Head_term (term, type_),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply (Mixfix.Leaf atom, arguments)
    when Option.is_some (Heads.macro_entity e ctx atom) ->
      let term, type_, rest = e.hooks.macro e ctx atom arguments None in
      (Heads.Head_term (term, type_), List.map (Operators.argument_of e) rest)
  | Mixfix.Apply (head, arguments) ->
      let head, earlier = head_of_tree rules e ctx head in
      (head, earlier @ List.map (Operators.argument_of e) arguments)
  | Mixfix.Section_ends (name, left, right, arguments) ->
      (* Agda names the binders of a section [section]. *)
      let left_binder = Core.explicit "section"
      and right_binder = Core.explicit "section" in
      let left_type = Session.eval e ctx (Session.fresh_meta e ctx) in
      let left_ctx = Session.bind e ctx "" left_binder left_type in
      let right_type =
        Session.eval e left_ctx (Session.fresh_meta e left_ctx)
      in
      let inner = Session.bind e left_ctx "" right_binder right_type in
      let body, body_type =
        rules.infer_tree e inner
          (Mixfix.Operator
             ( name,
               left,
               Operators.section_ends_operands ctx.level left right arguments ))
      in
      let codomain =
        Core.Pi
          ( right_binder,
            Session.quote e left_ctx right_type,
            Session.quote e inner body_type )
      in
      ( Heads.Head_term
          ( Core.Lam (left_binder, Core.Lam (right_binder, body)),
            Core.VPi
              ( left_binder,
                left_type,
                { Core.env = ctx.env; Core.body = codomain } ) ),
        [] )
  | Mixfix.Section_holes (name, origin, holes, arguments) ->
      (* [C [_≈_]]: bind the open holes from left to right. *)
      let binder = Core.explicit "section" in
      let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
      let inner = Session.bind e ctx "" binder domain in
      let body, body_type =
        rules.infer_tree e inner
          (Operators.section_first_hole ctx.level name origin holes arguments)
      in
      ( Heads.Head_term
          ( Core.Lam (binder, body),
            Core.VPi
              ( binder,
                domain,
                {
                  Core.env = ctx.env;
                  Core.body = Session.quote e inner body_type;
                } ) ),
        [] )
  | Mixfix.Section
      (((Mixfix.Before | Mixfix.Within _) as side), name, origin, arguments) ->
      (* [(_∙ e)] and [[ e ,_]]: bind the missing operand without bringing
         a source name into scope. As Agda, the binder is named [section]. *)
      let binder = Core.explicit "section" in
      let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
      let inner = Session.bind e ctx "" binder domain in
      let body, body_type =
        rules.infer_tree e inner
          (Mixfix.Operator
             ( name,
               origin,
               Operators.section_operands ctx.level side origin arguments ))
      in
      ( Heads.Head_term
          ( Core.Lam (binder, body),
            Core.VPi
              ( binder,
                domain,
                {
                  Core.env = ctx.env;
                  Core.body = Session.quote e inner body_type;
                } ) ),
        [] )
  | Mixfix.Operator (name, origin, arguments)
    when match Operators.notation_entry e ctx name origin with
         | Some { entity = Session.Notation _; _ } -> true
         | _ -> false -> (
      (* A notation from a [syntax] declaration: its target applied to the
         holes in the target's order, with the names in binder holes bound in
         the argument they belong to. A qualified one, as [x SR.≈⟨ p ⟩ y],
         is the notation of that module. *)
      match Operators.notation_entry e ctx name origin with
      | Some { entity = Session.Notation notation; _ } ->
          (* A plain delimiter may also belong to an operator with open
             holes. A qualified syntax declaration still needs every operand. *)
          if
            List.exists
              (function Mixfix.Section_operand _ -> true | _ -> false)
              arguments
          then
            Session.fail e origin.first
              "a notation can only be used with all of its parts";
          let holes = Array.of_list arguments in
          let binder index =
            if index = Session.anonymous_binder then
              {
                Parse.first = origin.first;
                last = origin.first;
                form = Underscore;
              }
            else
              match holes.(index) with
              | Mixfix.Leaf
                  ({ form = Parse.Ident | Parse.Underscore; _ } as atom :
                    Parse.expr)
                when atom.first = atom.last ->
                  atom
              | Mixfix.Leaf ({ form = Parse.Paren _; _ } as atom) -> atom
              | tree ->
                  Session.fail e
                    (Operators.tree_token e tree)
                    "this notation binds a variable here: a name is expected"
          in
          ( Heads.head_of_use e ctx origin.first notation.Session.target,
            List.map
              (fun (visibility, arg_name, binders, body) ->
                {
                  Operators.arg_visibility = Operators.visibility_of visibility;
                  Operators.arg_name;
                  Operators.arg_tree = holes.(body);
                  Operators.arg_binders = List.map binder binders;
                  Operators.arg_checker = None;
                })
              notation.plan )
      | _ -> raise (Core.Internal "not a notation"))
  | Mixfix.Operator (name, origin, arguments)
  | Mixfix.Section (Mixfix.After, name, origin, arguments) ->
      (* With the last operand missing, [(e ∙_)], this is the operator applied
         to the operands that are there. *)
      let head =
        if Operators.qualified_operator origin then
          match
            Option.bind (Session.qualifier e origin) (fun scope ->
                Scope.find scope name)
          with
          | Some entry -> Heads.head_of_use e ctx origin.first entry.entity
          | None -> Session.fail e origin.first ("not in scope: " ^ name)
        else Heads.head_of_name e ctx origin.first name
      in
      Session.note_parts e origin.first name;
      ( head,
        List.map
          (fun tree ->
            {
              Operators.arg_visibility = Core.Explicit;
              Operators.arg_name = None;
              Operators.arg_tree = tree;
              Operators.arg_binders = [];
              Operators.arg_checker = None;
            })
          arguments )

(* An argument in which a notation binds names: a function of them. *)
and check_argument (rules : Expression_context.checker) e ctx
    (argument : Operators.argument) expected =
  match argument.Operators.arg_checker with
  | Some checker -> checker ctx expected
  | None -> check_written_argument rules e ctx argument expected

and check_written_argument (rules : Expression_context.checker) e ctx
    (argument : Operators.argument) expected =
  match argument.Operators.arg_binders with
  | [] ->
      let first_meta = Core.meta_count e.Session.core in
      let checked =
        rules.check_tree ~as_operand:true e ctx argument.arg_tree expected
      in
      (match
         empty_implicit_operand e ctx argument expected ~first_meta checked
       with
      | None -> ()
      | Some proof -> complete_empty_implicit e proof);
      checked
  | first :: _ as binders ->
      (* A syntax binder stands for an ordinary lambda, including a path
         lambda with both endpoint checks. Its body is already parsed. *)
      let names =
        List.map
          (fun (atom : Parse.expr) ->
            let spelling, pattern =
              match atom.form with
              | Parse.Paren inner -> ("_", Some inner)
              | Parse.Underscore -> ("_", None)
              | _ -> (Operators.binder_spelling e atom.first, None)
            in
            ( atom.first,
              spelling,
              Core.Explicit,
              None,
              false,
              false,
              pattern,
              None ))
          binders
      in
      let continuation ctx expected =
        rules.check_tree ~as_operand:true e ctx argument.arg_tree expected
      in
      Expression_binders.check_lambda rules ~continuation e ctx first.first
        names first expected

and select_postfix_projection (rules : Expression_context.checker) e ctx
    (field : Parse.expr) candidates term type_ =
  let record = Heads.principal_record e ctx field.first type_ in
  let chosen = Heads.projection_for_record e field.first candidates record in
  Session.warn_entity_use e field.first chosen;
  Session.note_entity e field.last chosen;
  match chosen with
  | Session.Global { id; _ } when Session.Ids.mem e.Session.session.fields id ->
      Heads.postfix_projection e ctx field.first term type_ id
  | chosen -> (
      match Heads.head_of_entity ~last:field.last e ctx field.first chosen with
      | Heads.Head_term (projection, projection_type) -> (
          match
            Heads.instance_projection ~check:rules.check_argument e ctx
              field.first chosen projection_type term type_ []
          with
          | Some projected -> projected
          | None ->
              let record =
                {
                  Operators.arg_visibility = Core.Explicit;
                  Operators.arg_name = None;
                  Operators.arg_tree = Mixfix.Leaf field;
                  Operators.arg_binders = [];
                  Operators.arg_checker =
                    Some
                      (fun ctx expected ->
                        Session.unify e ctx field.first type_ expected;
                        term);
                }
              in
              rules.apply_arguments e ctx field.first projection projection_type
                [ record ])
      | _ -> raise (Core.Internal "an overloaded projection names a definition")
      )

and postpone_projection e ctx (field : Parse.expr) candidates receiver
    receiver_type =
  Core.set_origin e.Session.core field.first;
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let constructor_meta = Core.meta_count e.core in
  let term = Metas.typed_meta e ctx field.first type_ in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = Session.eval e ctx term;
      constructor_type = type_;
      constructor_token = field.first;
      constructor_candidates = [];
      constructor_operands =
        Session.Postponed_projection
          {
            projection_receiver = receiver;
            projection_receiver_type = receiver_type;
            projection_candidates = candidates;
            projection_last = field.last;
            projection_erasing = e.erasing;
            projection_compile_time = e.compile_time;
          };
    }
    :: e.constructor_obligations;
  (term, type_)

and apply_arguments (rules : Expression_context.checker) e ctx token term type_
    arguments =
  let uses = Core.telescope_uses type_ arguments in
  apply_with_instances rules e ctx token uses [] term type_ arguments

and apply_with_instances (rules : Expression_context.checker) e ctx token uses
    pending term type_ arguments =
  match arguments with
  | [] ->
      List.iter
        (fun (token, binder, domain, meta) ->
          ignore (Instances.resolve_binder ~meta e ctx token binder domain))
        (List.rev pending);
      (term, type_)
  | {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (Session.overloaded_field e ctx field) ->
      (* [r .π] with an overloaded [π] is [π r]: the type of [r] chooses. *)
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let candidates = Option.get (Session.overloaded_field e ctx field) in
      let term, type_ =
        match type_ with
        | Core.VFlex _
          when List.for_all
                 (function
                   | Session.Global { id; _ } ->
                       Session.Ids.mem e.Session.session.fields id
                       && not
                            (Session.Ids.mem e.session.irrelevant id
                            || Session.Ids.mem e.session.erased id)
                   | _ -> false)
                 candidates ->
            postpone_projection e ctx field candidates term type_
        | _ -> select_postfix_projection rules e ctx field candidates term type_
      in
      apply_with_instances rules e ctx token uses pending term type_ rest
  | {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Session.field_of e ctx field <> None ->
      (* [r .π] is the field [π] of [r]. *)
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let projection, entity = Option.get (Session.field_of e ctx field) in
      Session.note_global e field.last projection;
      Heads.check_alias_use ~last:field.last e field.first entity;
      Session.warn_named_use e field.first projection;
      let term, type_ =
        Heads.postfix_projection e ctx field.first term type_ projection
      in
      apply_with_instances rules e ctx token uses pending term type_ rest
  | {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (Session.copied_field e ctx field) ->
      (* [r .π] supplies the record with the visibility of the copied
         projection. In particular, [open R {{...}}] makes it [π {{r}}]. *)
      let id, prefix = Option.get (Session.copied_field e ctx field) in
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let projection, projection_type = rules.infer e ctx field in
      let record =
        {
          Operators.arg_visibility = Session.copied_field_visibility e id prefix;
          Operators.arg_name = None;
          Operators.arg_tree = Mixfix.Leaf field;
          Operators.arg_binders = [];
          Operators.arg_checker =
            Some
              (fun ctx expected ->
                Session.unify e ctx field.first type_ expected;
                term);
        }
      in
      let term, type_ =
        apply_arguments rules e ctx field.first projection projection_type
          [ record ]
      in
      apply_with_instances rules e ctx token uses pending term type_ rest
  | argument :: rest -> (
      let argument_token = Operators.tree_token e argument.Operators.arg_tree in
      match Core.force e.core type_ with
      | Core.VPi (binder, domain, closure) ->
          let matches =
            binder.Core.visibility = argument.arg_visibility
            &&
            match argument.arg_name with
            | None -> true
            | Some name -> String.equal name binder.name
          in
          if matches && binder.irrelevant then (
            (* Keep checked evidence with the erased argument so conversion
               can use it to fill an irrelevant underscore. *)
            e.erasing <- e.erasing + 1;
            let proof =
              Session.erased_position e binder.erased (fun () ->
                  check_argument rules e ctx argument domain)
            in
            e.erasing <- e.erasing - 1;
            let erased = Core.App (Core.Def Core.erased, proof) in
            let argument_value =
              if Core.uses_argument uses closure.Core.body then
                Session.eval e ctx erased
              else Core.VDef (Core.erased, [])
            in
            apply_with_instances rules e ctx token uses pending
              (Core.App (term, erased))
              (Core.instantiate e.core closure argument_value)
              rest)
          else if matches then (
            let first_meta = Core.meta_count e.core in
            let value =
              Session.erased_position e binder.erased (fun () ->
                  check_argument rules e ctx argument domain)
            in
            let empty_implicit =
              empty_implicit_operand e ctx argument domain ~first_meta value
            in
            (* Check the operand first. Its inferred family may now ignore
               the value, even when the written codomain mentions it. *)
            let argument_value =
              if Core.codomain_needs_argument ?uses e.core closure then
                Session.argument_value e ctx value
              else Core.VDef (Core.erased, [])
            in
            let applied = Core.App (term, value) in
            let output = Core.instantiate e.core closure argument_value in
            match (empty_implicit, rest) with
            | None, _ | Some _, [] ->
                apply_with_instances rules e ctx token uses pending applied
                  output rest
            | Some proof, _ :: _ ->
                (* A following operand can determine the environment of this
                   proof. Keep the pending check within this application. *)
                let depth = Core.depth e.core in
                Core.enter e.core;
                Fun.protect
                  ~finally:(fun () -> Core.restore_depth e.core depth)
                  (fun () ->
                    let checked =
                      apply_with_instances rules e ctx token uses pending
                        applied output rest
                    in
                    Metas.retry_equations e;
                    complete_empty_implicit e proof;
                    checked))
          else if binder.visibility = Core.Implicit && binder.irrelevant then (
            Core.set_origin e.core token;
            let evidence =
              Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
            in
            apply_with_instances rules e ctx token uses pending
              (Core.App (term, evidence))
              (Core.instantiate e.core closure (Session.eval e ctx evidence))
              arguments)
          else if binder.visibility = Core.Implicit then (
            Core.set_origin e.core token;
            let meta = Metas.omitted_meta e ctx token binder closure domain in
            apply_with_instances rules e ctx token uses pending
              (Core.App (term, meta))
              (Core.instantiate e.core closure (Session.eval e ctx meta))
              arguments)
          else if binder.visibility = Core.Instance && binder.irrelevant then
            (* The value is erased, but its type can depend on operands that
               come later. Require evidence after checking those operands. *)
            let evidence = Instances.irrelevant_evidence e ctx argument_token in
            let argument = Core.App (Core.Def Core.erased, evidence) in
            apply_with_instances rules e ctx token uses
              ((argument_token, binder, domain, evidence) :: pending)
              (Core.App (term, argument))
              (Core.instantiate e.core closure (Session.eval e ctx argument))
              arguments
          else if binder.visibility = Core.Instance then
            let term, type_ =
              Heads.insert_instance e ctx argument_token term binder domain
                closure
            in
            apply_with_instances rules e ctx token uses pending term type_
              arguments
          else Session.fail e argument_token "unexpected hidden argument"
      | Core.VFlex (meta, _)
        when argument.arg_visibility = Core.Explicit
             && Options.cubical e.options <> `None
             && List.exists
                  (fun obligation ->
                    Core.tick e.core;
                    obligation.Session.constructor_meta = meta
                    &&
                    match obligation.constructor_operands with
                    | Session.Postponed_lambda _ -> true
                    | _ -> false)
                  e.constructor_obligations
             && Metas.settle_constructors e
             && Core.meta_solved e.core meta ->
          (* Later operands may have fixed the domain of a delayed motive.
             Its result can be a path, so inspect the checked motive before
             committing to a Pi for the next argument. *)
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      (* An earlier equation can determine that the result at a
         point is itself a path. Retry it before refining to a Pi. *)
      | Core.VFlex (meta, _)
        when argument.arg_visibility = Core.Explicit
             && Options.cubical e.options <> `None
             && (match Core.spine_view [] term with
                | Core.Def id, _ -> Session.builtin e "PATHAPPLY" = Some id
                | _ -> false)
             && Core.postponed e.core <> []
             &&
             (Metas.retry_equations e;
              Core.meta_solved e.core meta) ->
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | Core.VFlex (meta, _)
        when argument.arg_visibility <> Core.Explicit
             && argument.arg_name <> None
             && (match term with Core.Var _ -> true | _ -> false)
             && Core.postponed e.core <> []
             &&
             (Metas.settle_pending ~defer:true e;
              Core.meta_solved e.core meta) ->
          (* The action of a do bind can determine the hidden telescope of
             its result only after the monad instances agree. Lookup needs
             the actual binder names. Retry only after solving the head. *)
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | Core.VFlex _ as flexible
        when argument.arg_visibility = Core.Explicit
             || argument.arg_visibility = Core.Implicit
                && argument.arg_name = None && argument.arg_binders = []
                && argument.arg_checker = None
                && match term with Core.Var _ -> true | _ -> false -> (
          (* For [λ f → f {x}], keep the written visibility in the guarded
             equation. Another constraint must still determine the type of
             [f]. Named arguments need the actual telescope for lookup. *)
          let binder =
            {
              (Core.explicit "_") with
              Core.visibility = argument.arg_visibility;
            }
          in
          match
            Metas.refine_to_function ~guard:true e ctx argument_token binder
              flexible
          with
          | Some type_ ->
              apply_with_instances rules e ctx token uses pending term type_
                arguments
          | None -> not_a_function e ctx argument_token flexible)
      | other
        when argument.arg_visibility = Core.Explicit
             && argument.arg_name = None
             && Session.path_type e other <> None ->
          (* [p r] for [p : PathP A x y] is [p @ r : A r]. *)
          let level, family, x, y = Option.get (Session.path_type e other) in
          let point =
            check_argument rules e ctx argument (Session.interval_type e token)
          in
          let quoted value = Session.quote e ctx value in
          let term =
            Session.path_application e argument_token
              (quoted level, quoted family, quoted x, quoted y)
              term point
          in
          apply_with_instances rules e ctx token uses pending term
            (Core.apply e.core family (Session.eval e ctx point))
            rest
      | Core.VBlocked (_, _, blocker)
        when blocker >= 0 && Instances.resolve_blocker e blocker ->
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | other -> not_a_function e ctx argument_token other)

and not_a_function e ctx token type_ =
  Session.fail e token
    (Printf.sprintf "%s is not a function type, but it is applied"
       (Session.show e ctx type_))
