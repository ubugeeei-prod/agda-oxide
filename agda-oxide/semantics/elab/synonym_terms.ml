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
        (synonym_operands ~apply ~check e place ~reference given arguments)
        expected
  | Session.P_var (name, _) -> (
      match List.assoc_opt name given with
      | Some (Some (argument : Operators.argument)) ->
          check e ctx argument expected
      | Some None | None -> Metas.typed_meta e ctx token expected)
  | Session.P_wild -> Metas.typed_meta e ctx token expected
  | Session.P_literal (literal, _) -> (
      match Session.type_of e ctx (Core.VLit literal) with
      | Some actual ->
          Session.unify e ctx token actual expected;
          Core.Lit literal
      | None -> Session.fail e token "the literal type is unavailable")
  | Session.P_absurd _ | Session.P_dot _ | Session.P_as _ | Session.P_forced _
    ->
      Session.fail e token
        "this pattern synonym cannot be used in an expression"

and synonym_operands ~apply ~check e place ~reference given
    (arguments : Session.arg_pattern list) =
  List.map
    (fun (argument : Session.arg_pattern) ->
      {
        Operators.arg_visibility = argument.Session.visibility;
        Operators.arg_name = argument.argument;
        Operators.arg_tree = place;
        Operators.arg_binders = [];
        Operators.arg_checker =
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
let check_synonym ~apply ~check ~path_boundary e ctx place ~reference
    (synonym : Session.synonym) arguments expected =
  let token = Operators.tree_token e place in
  let given, missing = aligned e place synonym arguments in
  let rec under (ctx : Session.ctx) given missing expected =
    Core.tick e.Session.core;
    match (missing, Core.force e.core expected) with
    (* The expanded body is checked just like a written lambda body.
       An omitted hidden binder does not consume a synonym parameter. *)
    | _, Core.VPi (binder, domain, closure)
      when binder.Core.visibility <> Core.Explicit ->
        Core.Lam
          ( binder,
            under
              (Session.bind e ctx "" binder domain)
              given missing
              (Core.instantiate e.core closure
                 (Core.VRigid (ctx.Context.level, []))) )
    | [], _ ->
        synonym_term ~apply ~check e ctx place ~reference given
          synonym.Session.stands_for expected
    | parameter :: rest, other -> (
        let level = ctx.level in
        let body binder domain result =
          let variable =
            {
              Operators.arg_visibility = Core.Explicit;
              Operators.arg_name = None;
              Operators.arg_tree = place;
              Operators.arg_binders = [];
              Operators.arg_checker =
                Some
                  (fun (ctx : Session.ctx) expected ->
                    let index = ctx.Context.level - 1 - level in
                    Heads.relevant_use ~parameter e ctx token index;
                    Session.unify e ctx token (List.nth ctx.types index)
                      expected;
                    Core.Var index);
            }
          in
          under
            (Session.bind e ctx "" binder domain)
            ((parameter, Some variable) :: given)
            rest result
        in
        let fresh = Core.VRigid (level, []) in
        match other with
        | Core.VPi (binder, domain, closure) ->
            let binder = { binder with Core.name = parameter } in
            Core.Lam
              ( binder,
                body binder domain (Core.instantiate e.core closure fresh) )
        | _ -> (
            match Session.path_type e other with
            | Some (_, family, left, right) ->
                (* The omitted argument is an interval variable. Like a
                 written path lambda, the synonym must meet both endpoints. *)
                let binder = Core.explicit parameter in
                let term =
                  body binder
                    (Session.interval_type e token)
                    (Core.apply e.core family fresh)
                in
                path_boundary e ctx token family term left right;
                Core.Lam (binder, term)
            | None ->
                Session.fail e token
                  (Printf.sprintf
                     "the pattern synonym %s needs %d more argument%s to have \
                      the type %s"
                     synonym.synonym_name (List.length missing)
                     (if List.length missing = 1 then "" else "s")
                     (Session.show e ctx other))))
  in
  under ctx given missing expected

(* Without a type to check against, the constructor at the top of the
   pattern gives one, provided it is the only constructor of its name. *)
let infer_synonym ~apply ~check e ctx place ~reference
    (synonym : Session.synonym) arguments =
  let token = Operators.tree_token e place in
  match (aligned e place synonym arguments, synonym.Session.stands_for) with
  | (given, []), Session.P_con ([ id ], operands, _) ->
      let operands =
        synonym_operands ~apply ~check e place ~reference given operands
      in
      let type_, operands =
        Heads.constructor_fields ~check e ctx id [] operands
      in
      apply e ctx token (Core.Con id) type_ operands
  | (_, []), Session.P_literal (literal, _) -> (
      match Session.type_of e ctx (Core.VLit literal) with
      | Some type_ -> (Core.Lit literal, type_)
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
