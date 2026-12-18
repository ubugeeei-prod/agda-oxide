let complete_empty_implicit, empty_implicit_operand, empty_implicit =
  Expression_context.
    (complete_empty_implicit, empty_implicit_operand, empty_implicit)

let rec head_of_tree (rules : Expression_context.checker) (e : Session.state)
    ctx (tree : Parse.expr Mixfix.tree) =
  match Heads.apply_macro e ctx tree None with
  | Some (term, type_) -> (Heads.Head_term (term, type_), [])
  | None -> ordinary_head rules e ctx tree

and ordinary_head rules e ctx tree =
  match tree with
  | Mixfix.Section_operand (origin, level) ->
      (Heads.head_of_local e ctx origin.last (ctx.Context.level - level - 1), [])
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
      ( Heads.Head_term (Term.Lit literal, type_),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), quoted :: arguments)
    when Session.text e keyword.first = "quoteTerm" ->
      (* Agda infers the quoted term, then reflects it. *)
      let outer = e.quoted_patterns in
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
  | Mixfix.Apply (head, arguments) ->
      (* In [(_,_) x], a parenthesis around the constructor name
         must not force selection before the arguments are available. *)
      let head =
        match head with
        | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } ->
            let rec ungroup (expr : Parse.expr) =
              match expr.form with
              | Parse.Paren inner ->
                  Term.tick e.core;
                  ungroup inner
              | Parse.Ident
                when expr.first = expr.last
                     && Context.lookup ctx (Session.text e expr.first) < 0 -> (
                  match Session.find_entity e expr with
                  | Some (Session.Constructors (_ :: _ :: _)) ->
                      Mixfix.Leaf expr
                  | _ -> head)
              | _ -> head
            in
            ungroup inner
        | _ -> head
      in
      let head, earlier = head_of_tree rules e ctx head in
      (head, earlier @ List.map (Operators.argument_of e) arguments)
  | Mixfix.Section_ends (name, left, right, arguments) ->
      (* Agda names the binders of a section [section]. *)
      let left_binder = Term.explicit "section"
      and right_binder = Term.explicit "section" in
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
        Term.Pi
          ( right_binder,
            Session.quote e left_ctx right_type,
            Session.quote e inner body_type )
      in
      ( Heads.Head_term
          ( Term.Lam (left_binder, Term.Lam (right_binder, body)),
            Term.VPi
              (left_binder, left_type, { Term.env = ctx.env; body = codomain })
          ),
        [] )
  | Mixfix.Section_holes (name, origin, holes, arguments) ->
      (* [C [_≈_]]: bind the open holes from left to right. *)
      let binder = Term.explicit "section" in
      let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
      let inner = Session.bind e ctx "" binder domain in
      let body, body_type =
        rules.infer_tree e inner
          (Operators.section_first_hole ctx.level name origin holes arguments)
      in
      ( Heads.Head_term
          ( Term.Lam (binder, body),
            Term.VPi
              ( binder,
                domain,
                { Term.env = ctx.env; body = Session.quote e inner body_type }
              ) ),
        [] )
  | Mixfix.Section
      (((Mixfix.Before | Mixfix.Within _) as side), name, origin, arguments) ->
      (* [(_∙ e)] and [[ e ,_]]: bind the missing operand without bringing
         a source name into scope. As Agda, the binder is named [section]. *)
      let binder = Term.explicit "section" in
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
          ( Term.Lam (binder, body),
            Term.VPi
              ( binder,
                domain,
                { Term.env = ctx.env; body = Session.quote e inner body_type }
              ) ),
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
                  arg_name;
                  arg_tree = holes.(body);
                  arg_binders = List.map binder binders;
                  arg_checker = None;
                })
              notation.plan )
      | _ -> raise (Term.Internal "not a notation"))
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
              Operators.arg_visibility = Term.Explicit;
              arg_name = None;
              arg_tree = tree;
              arg_binders = [];
              arg_checker = None;
            })
          arguments )

(* An argument in which a notation binds names: a function of them. *)
and check_argument rules e ctx (argument : Operators.argument) expected =
  match argument.Operators.arg_checker with
  | Some checker -> checker ctx expected
  | None -> check_written_argument rules e ctx argument expected

and check_written_argument (rules : Expression_context.checker) e ctx
    (argument : Operators.argument) expected =
  let module Binders = Expression_binders in
  match argument.Operators.arg_binders with
  | [] ->
      let first_meta = Term.meta_count e.Session.core in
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
              Term.Explicit,
              None,
              false,
              None,
              pattern,
              None ))
          binders
      in
      let continuation ctx expected =
        rules.check_tree ~as_operand:true e ctx argument.arg_tree expected
      in
      Binders.check_lambda rules ~continuation e ctx first.first names first
        expected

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
              let record : Operators.argument =
                {
                  arg_visibility = Term.Explicit;
                  arg_name = None;
                  arg_tree = Mixfix.Leaf field;
                  arg_binders = [];
                  arg_checker =
                    Some
                      (fun ctx expected ->
                        Session.unify e ctx field.first type_ expected;
                        term);
                }
              in
              rules.apply_arguments e ctx field.first projection projection_type
                [ record ])
      | _ -> raise (Term.Internal "an overloaded projection names a definition")
      )

and postpone_projection e ctx (field : Parse.expr) candidates receiver
    receiver_type =
  Term.set_origin e.Session.core field.first;
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let constructor_meta = Term.meta_count e.core in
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

and apply_arguments rules e ctx token term type_ arguments =
  let uses = Term.telescope_uses type_ arguments in
  apply_with_instances rules e ctx token uses [] term type_ arguments

and apply_with_instances rules e ctx token uses pending term type_ arguments =
  match arguments with
  | [] ->
      List.iter
        (fun (token, binder, domain, meta) ->
          ignore (Instances.resolve_binder ~meta e ctx token binder domain))
        (List.rev pending);
      (term, type_)
  | {
      Operators.arg_visibility = Term.Explicit;
      arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (Session.overloaded_field e ctx field) ->
      (* [r .π] with an overloaded [π] is [π r]: the type of [r] chooses. *)
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let candidates = Option.get (Session.overloaded_field e ctx field) in
      let term, type_ =
        match type_ with
        | Term.VFlex _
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
      Operators.arg_visibility = Term.Explicit;
      arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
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
      Operators.arg_visibility = Term.Explicit;
      arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (Session.copied_field e ctx field) ->
      (* [r .π] supplies the record with the visibility of the copied
         projection. In particular, [open R {{...}}] makes it [π {{r}}]. *)
      let id, prefix = Option.get (Session.copied_field e ctx field) in
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let projection, projection_type = rules.infer e ctx field in
      let record : Operators.argument =
        {
          arg_visibility = Session.copied_field_visibility e id prefix;
          arg_name = None;
          arg_tree = Mixfix.Leaf field;
          arg_binders = [];
          arg_checker =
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
      match Eval.force e.core type_ with
      | Term.VPi (binder, domain, closure) ->
          let matches =
            binder.Term.visibility = argument.arg_visibility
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
            let erased = Term.App (Term.Def Term.erased, proof) in
            let argument_value =
              if Term.uses_argument uses closure.Term.body then
                Session.eval e ctx erased
              else Term.VDef (Term.erased, [])
            in
            apply_with_instances rules e ctx token uses pending
              (Term.App (term, erased))
              (Eval.instantiate e.core closure argument_value)
              rest)
          else if matches then (
            let first_meta = Term.meta_count e.core in
            let solved = Term.solved_count e.core in
            let value =
              Session.erased_position e binder.erased (fun () ->
                  Heads.check_operand rules.check_argument e ctx term argument
                    domain)
            in
            let empty_implicit =
              empty_implicit_operand e ctx argument domain ~first_meta value
            in
            if rest <> [] then
              Expression_context.retry_operands e solved domain closure;
            (* Check the operand first. Its inferred family may now ignore
               the value, even when the written codomain mentions it. *)
            let argument_value =
              if Term.codomain_needs_argument ?uses e.core closure then
                Session.argument_value e ctx value
              else Term.VDef (Term.erased, [])
            in
            let applied = Term.App (term, value) in
            let output = Eval.instantiate e.core closure argument_value in
            match (empty_implicit, rest) with
            | None, _ | Some _, [] ->
                apply_with_instances rules e ctx token uses pending applied
                  output rest
            | Some proof, _ :: _ ->
                (* A following operand can determine the environment of this
                   proof. Keep the pending check within this application. *)
                let depth = Term.depth e.core in
                Term.enter e.core;
                Fun.protect
                  ~finally:(fun () -> Term.restore_depth e.core depth)
                  (fun () ->
                    let checked =
                      apply_with_instances rules e ctx token uses pending
                        applied output rest
                    in
                    Metas.retry_equations e;
                    complete_empty_implicit e proof;
                    checked))
          else if binder.visibility = Term.Implicit && binder.irrelevant then (
            Term.set_origin e.core token;
            let evidence =
              Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
            in
            apply_with_instances rules e ctx token uses pending
              (Term.App (term, evidence))
              (Eval.instantiate e.core closure (Session.eval e ctx evidence))
              arguments)
          else if binder.visibility = Term.Implicit then (
            Term.set_origin e.core token;
            let meta = Metas.omitted_meta e ctx token binder closure domain in
            apply_with_instances rules e ctx token uses pending
              (Term.App (term, meta))
              (Eval.instantiate e.core closure (Session.eval e ctx meta))
              arguments)
          else if binder.visibility = Term.Instance && binder.irrelevant then
            (* The value is erased, but its type can depend on operands that
               come later. Require evidence after checking those operands. *)
            let evidence = Instances.irrelevant_evidence e ctx argument_token in
            let argument = Term.App (Term.Def Term.erased, evidence) in
            apply_with_instances rules e ctx token uses
              ((argument_token, binder, domain, evidence) :: pending)
              (Term.App (term, argument))
              (Eval.instantiate e.core closure (Session.eval e ctx argument))
              arguments
          else if binder.visibility = Term.Instance then
            let term, type_ =
              Heads.insert_instance e ctx argument_token term binder domain
                closure
            in
            apply_with_instances rules e ctx token uses pending term type_
              arguments
          else Session.fail e argument_token "unexpected hidden argument"
      | Term.VFlex (meta, _)
        when argument.arg_visibility = Term.Explicit
             && Options.cubical e.options <> `None
             && List.exists
                  (fun obligation ->
                    Term.tick e.core;
                    obligation.Session.constructor_meta = meta
                    &&
                    match obligation.constructor_operands with
                    | Session.Postponed_lambda _ -> true
                    | _ -> false)
                  e.constructor_obligations
             && Metas.settle_constructors e
             && Term.meta_solved e.core meta ->
          (* Later operands may have fixed the domain of a delayed motive.
             Its result can be a path, so inspect the checked motive before
             committing to a Pi for the next argument. *)
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      (* An earlier equation can determine that the result at a
         point is itself a path. Retry it before refining to a Pi. *)
      | Term.VFlex (meta, _)
        when argument.arg_visibility = Term.Explicit
             && Options.cubical e.options <> `None
             && (match Term.spine_view [] term with
                | Term.Def id, _ -> Session.builtin e "PATHAPPLY" = Some id
                | _ -> false)
             && Term.postponed e.core <> []
             &&
             (Metas.retry_equations e;
              Term.meta_solved e.core meta) ->
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | Term.VFlex (meta, _)
        when argument.arg_visibility <> Term.Explicit
             && argument.arg_name <> None
             && (match term with Term.Var _ -> true | _ -> false)
             && Term.postponed e.core <> []
             &&
             (Metas.settle_pending ~defer:true e;
              Term.meta_solved e.core meta) ->
          (* The action of a do bind can determine the hidden telescope of
             its result only after the monad instances agree. Lookup needs
             the actual binder names. Retry only after solving the head. *)
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | Term.VFlex (meta, spine) when Instances.resolve_projection e meta spine
        ->
          (* Inspect a projected carrier before refining it to a Pi.
             A path here accepts an interval argument instead. *)
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | Term.VFlex (meta, Term.EApp _ :: _)
        when argument.arg_visibility = Term.Explicit
             && argument.arg_name = None
             && Options.cubical e.options <> `None
             && Instances.resolve_index e term meta ->
          (* An overloaded composition can return a path. Resolve a pending
             instance that takes the result family as a class argument
             before imposing a function type for the next application. *)
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | Term.VFlex _ as flexible
        when argument.arg_visibility = Term.Explicit
             || argument.arg_visibility = Term.Implicit
                && argument.arg_name = None && argument.arg_binders = []
                && argument.arg_checker = None
                && match term with Term.Var _ -> true | _ -> false -> (
          (* For [λ f → f {x}], keep the written visibility in the guarded
             equation. Another constraint must still determine the type of
             [f]. Named arguments need the actual telescope for lookup. *)
          (* A proof argument determines the relevance of this provisional
             Pi before the guarded equation meets its actual type. *)
          let irrelevant =
            Options.prop e.options
            && argument.arg_checker = None
            && argument.arg_binders = []
            &&
            match argument.arg_tree with
            | Mixfix.Leaf { Parse.form = Parse.Ident; first; last }
              when first = last ->
                let index = Context.lookup ctx (Session.text e first) in
                index >= 0
                && Session.proposition e ctx (List.nth ctx.types index)
            | _ -> false
          in
          let binder =
            {
              (Term.explicit "_") with
              Term.visibility = argument.arg_visibility;
              irrelevant;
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
        when argument.arg_visibility = Term.Explicit
             && argument.arg_name = None
             && Session.path_type e other <> None ->
          (* [p r] for [p : PathP A x y] is [p @ r : A r]. *)
          let level, family, x, y = Option.get (Session.path_type e other) in
          let point =
            check_argument rules e ctx argument (Session.interval_type e token)
          in
          (* The four inferred parameters are part of the path signature.
             Keep calls available to lossy inference at both endpoints. *)
          let quoted value = Eval.quote_signature e.core ctx.level value in
          let term =
            Session.path_application e argument_token
              (quoted level, quoted family, quoted x, quoted y)
              term point
          in
          apply_with_instances rules e ctx token uses pending term
            (Eval.apply e.core family (Session.eval e ctx point))
            rest
      | Term.VBlocked (_, _, blocker)
        when blocker >= 0
             && (Instances.resolve_blocker e blocker
                || Instances.resolve_index
                     ~prefer_common:
                       (Expression_context.local_function_action e ctx term
                          argument)
                     e term blocker
                || argument.arg_visibility = Term.Explicit
                   && argument.arg_name = None
                   && (Expression_context.retry_path_action e term blocker
                      || Expression_context.retry_subject_action e term blocker
                      || Metas.function_clause e ctx blocker type_)) ->
          apply_with_instances rules e ctx token uses pending term type_
            arguments
      | other -> not_a_function e ctx argument_token other)

and not_a_function e ctx token type_ =
  Session.fail e token
    (Printf.sprintf "%s is not a function type, but it is applied"
       (Session.show e ctx type_))
