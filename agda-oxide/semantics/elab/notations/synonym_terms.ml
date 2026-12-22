(* The names and visibilities that a declaration gives its parameters. *)
let parameters e written =
  List.map
    (fun (parameter, visibility) ->
      (Session.text e parameter, Operators.visibility_of visibility))
    written

(* A pattern synonym in an expression is the pattern it stands for, read as a
   term: constructors applied to what the synonym was applied to. A hidden
   parameter that was left out, and a wildcard, are to be inferred. [place]
   is the synonym where it is used. *)
let rec synonym_term ~apply ~check e ctx (place : Parse.expr Mixfix.tree)
    ~reference given pattern expected =
  let token = Operators.tree_token e place in
  match pattern with
  | Session.P_con (ids, arguments, _) ->
      Heads.check_constructor ~apply ~check e ctx token
        ~use:(Session.Synonym_use reference) ids
        (synonym_operands ~apply ~check e place ~reference given ids arguments)
        expected
  | Session.P_var (name, _) -> (
      match List.assoc_opt name given with
      | Some (Some (argument : Operators.argument)) ->
          check e ctx argument expected
      | Some None | None -> Metas.typed_meta e ctx token expected)
  | Session.P_wild -> Metas.typed_meta e ctx token expected
  | Session.P_literal (literal, _) -> (
      match Session.type_of e ctx (Term.VLit literal) with
      | Some actual ->
          Session.unify e ctx token actual expected;
          Term.Lit literal
      | None -> Session.fail e token "the literal type is unavailable")
  | Session.P_absurd _ | Session.P_dot _ | Session.P_as _ | Session.P_forced _
    ->
      Session.fail e token
        "this pattern synonym cannot be used in an expression"

and synonym_operands ~apply ~check e place ~reference given ids
    (arguments : Session.arg_pattern list) =
  (* A record pattern names even hidden fields explicitly. Restore the
     constructor telescope before applying the synonym as a term. *)
  let arguments =
    match ids with
    | [ id ] when List.exists Patterns.by_field arguments ->
        let binders = Patterns.field_binders e id in
        List.map2
          (fun (binder : Term.binder) pattern ->
            {
              Session.visibility = binder.visibility;
              argument = Some binder.name;
              pattern;
              origin = reference;
            })
          binders
          (Patterns.align_fields e binders arguments)
    | _ -> arguments
  in
  List.map
    (fun (argument : Session.arg_pattern) ->
      {
        Operators.arg_visibility = argument.Session.visibility;
        arg_name = argument.argument;
        arg_tree = place;
        arg_binders = [];
        arg_checker =
          Some
            (fun ctx expected ->
              synonym_term ~apply ~check e ctx place ~reference given
                argument.pattern expected);
      })
    arguments

let aligned e place (synonym : Session.synonym)
    (arguments : Operators.argument list) =
  match
    Synonyms.align
      ~visibility:(fun (argument : Operators.argument) ->
        argument.Operators.arg_visibility)
      ~name:(fun (argument : Operators.argument) -> argument.Operators.arg_name)
      synonym arguments
  with
  | Ok result -> result
  | Error reason ->
      Session.fail e
        (Operators.tree_token e place)
        (Printf.sprintf "the pattern synonym %s %s" synonym.Session.synonym_name
           reason)

(* Checked against a type, a synonym without all of its arguments is the
   function of those that are not there. *)
let check_synonym ~apply ~check ~path_boundary e (ctx : Session.ctx) place
    ~reference (synonym : Session.synonym) arguments expected =
  let token = Operators.tree_token e place in
  Synonyms.install_copies e token synonym;
  let given, missing = aligned e place synonym arguments in
  let rec under (ctx : Session.ctx) given missing expected =
    Term.tick e.Session.core;
    match (missing, Eval.force e.core expected) with
    (* The expanded body is checked just like a written lambda body.
       An omitted hidden binder does not consume a synonym parameter. *)
    | _, Term.VPi (binder, domain, closure)
      when binder.Term.visibility <> Term.Explicit ->
        Term.Lam
          ( binder,
            under
              (Session.bind e ctx "" binder domain)
              given missing
              (Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))) )
    | [], _ ->
        synonym_term ~apply ~check e ctx place ~reference given
          synonym.Session.stands_for expected
    | parameter :: rest, other -> (
        let level = ctx.level in
        let body binder domain result =
          let variable : Operators.argument =
            {
              arg_visibility = Term.Explicit;
              arg_name = None;
              arg_tree = place;
              arg_binders = [];
              arg_checker =
                Some
                  (fun (ctx : Session.ctx) expected ->
                    let index = ctx.level - 1 - level in
                    Heads.relevant_use ~parameter e ctx token index;
                    Session.unify e ctx token (List.nth ctx.types index)
                      expected;
                    Term.Var index);
            }
          in
          under
            (Session.bind e ctx "" binder domain)
            ((parameter, Some variable) :: given)
            rest result
        in
        let fresh = Term.VRigid (level, []) in
        (* A constructor synonym used as a section supplies a lambda
           before the enclosing action has determined its subject type.
           Refine the expected type as for a written explicit lambda. *)
        let other =
          match (other, synonym.stands_for) with
          | Term.VFlex _, Session.P_con (ids, fields, _)
            when match ids with
                 | [ _ ] -> true
                 | _ ->
                     (* The expansion can supply more fields than some
                   overloaded constructors accept. Require a unique
                   candidate before introducing argument callbacks. *)
                     Option.is_some
                       (Heads.constructor_from_arguments e ctx ids
                          (synonym_operands ~apply ~check e place ~reference
                             given ids fields)) ->
              Option.value ~default:other
                (Metas.refine_to_function e ctx token (Term.explicit parameter)
                   other)
          | _ -> other
        in
        match other with
        | Term.VPi (binder, domain, closure) ->
            let binder = { binder with Term.name = parameter } in
            Term.Lam
              ( binder,
                body binder domain (Eval.instantiate e.core closure fresh) )
        | _ -> (
            match Session.path_type e other with
            | Some (_, family, left, right) ->
                (* The omitted argument is an interval variable. Like a
                 written path lambda, the synonym must meet both endpoints. *)
                let binder = Term.explicit parameter in
                let term =
                  body binder
                    (Session.interval_type e token)
                    (Eval.apply e.core family fresh)
                in
                path_boundary e ctx token family term left right;
                Term.Lam (binder, term)
            | None ->
                Session.fail e token
                  (Printf.sprintf
                     "the pattern synonym %s needs %d more argument%s to have \
                      the type %s"
                     synonym.synonym_name (List.length missing)
                     (if List.length missing = 1 then "" else "s")
                     (Session.show e ctx other))))
  in
  match (missing, synonym.Session.stands_for) with
  | missing, Session.P_con ((_ :: _ :: _ as ids), fields, _)
    when (match (missing, Eval.force e.core expected) with
         | _ :: _, Term.VPi _ | [], Term.VFlex _ -> true
         | [], Term.VBlocked (_, _, blocker) -> blocker >= 0
         | _ -> false)
         && Option.is_none (Heads.constructor_result_head e ctx.level expected)
         && Option.is_none
              (Heads.constructor_from_arguments e ctx ids
                 (synonym_operands ~apply ~check e place ~reference given ids
                    fields)) ->
      (* A dependent application can determine the result later. Keep the
         written arguments before either eta expansion or expansion of
         the pattern itself introduces callbacks that cannot be saved.
         A constructor known by its field count needs no delay. *)
      Heads.postpone_constructor e ctx token
        ~head:(Session.Synonym_constructor (reference, synonym, place))
        ids arguments expected
  | _ -> under ctx given missing expected

(* A unique outer constructor supplies a type immediately. Local
   bindings with several candidates can wait for the type at a use. *)
let infer_synonym ~apply ~check e ctx place ~reference
    (synonym : Session.synonym) arguments =
  let token = Operators.tree_token e place in
  Synonyms.install_copies e token synonym;
  match (aligned e place synonym arguments, synonym.Session.stands_for) with
  | (given, []), Session.P_con (([ id ] as ids), operands, _) ->
      let operands =
        synonym_operands ~apply ~check e place ~reference given ids operands
      in
      let type_, operands =
        Heads.constructor_fields ~check e ctx id [] operands
      in
      apply e ctx token (Term.Con id) type_ operands
  | _, Session.P_con ((_ :: _ :: _ as ids), _, _)
    when e.Session.defer_local_types ->
      (* A local use can determine the outer constructor. Save the
         written arguments before expansion creates operand checkers.
         Recheck the entire pattern when the result type is known. *)
      let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
      let term =
        Heads.postpone_constructor e ctx token
          ~head:(Session.Synonym_constructor (reference, synonym, place))
          ids arguments expected
      in
      (term, expected)
  | (_, []), Session.P_literal (literal, _) -> (
      match Session.type_of e ctx (Term.VLit literal) with
      | Some type_ -> (Term.Lit literal, type_)
      | None -> Session.fail e token "the literal type is unavailable")
  | (_, []), _ ->
      Session.fail e token
        (Printf.sprintf
           "the type of the pattern synonym %s cannot be inferred here"
           synonym.synonym_name)
  | (_, _ :: _), _ ->
      Session.fail e token
        (Printf.sprintf
           "the pattern synonym %s needs all of its arguments where its type \
            is not known"
           synonym.synonym_name)
