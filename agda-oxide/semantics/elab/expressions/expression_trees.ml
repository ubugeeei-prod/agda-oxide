let check_kan_application, path_boundary, unannotated_lambda =
  Expression_systems.(check_kan_application, path_boundary, unannotated_lambda)

let relation_on_hidden_variables, specialize_relation =
  Expression_context.(relation_on_hidden_variables, specialize_relation)

let grouped_application = Expression_waiting.grouped_application
let binary_relation = Expression_relations.binary_relation

(* Wait only for actions that need an instance themselves. *)
let waits_for_section ~leading e ctx name origin args expected =
  Expression_context.waits_for_section ~leading e expected
  &&
  match Operators.operator_entry e ctx name origin with
  | Some { entity = Session.Constructors [ { constructor; _ } ]; _ }
    when not leading ->
      (* A pair section needs its expected family before its second
         field supplies a domain. An indexed constructor can supply its own. *)
      Term.eta_record e.core
        (Session.constructor_of e constructor).Term.datatype
  | Some { entity = Session.Global { id; prefix; _ }; _ } ->
      let op = Term.global e.core id in
      let rec explicit ty =
        Term.tick e.core;
        match ty with
        | Term.Pi ({ visibility = Term.Implicit; _ }, _, body) -> explicit body
        | _ -> ty
      in
      let ty = explicit op.type_ in
      let needs_instance =
        match ty with
        | Term.Pi ({ visibility = Term.Explicit; _ }, _, _) -> false
        | _ -> true
      in
      (* In [cong (p ∙_) q], composition gives the missing path domain. *)
      let path = function
        | Term.App (Term.App (Term.App (Term.App (Term.Def id, _), _), _), _) ->
            Session.builtin e "PATH" = Some id
            || Session.builtin e "PATHP" = Some id
        | _ -> false
      in
      let paths =
        match ty with
        | Term.Pi
            ( { visibility = Term.Explicit; _ },
              a,
              Term.Pi ({ visibility = Term.Explicit; _ }, b, _) ) ->
            path a && path b
        | _ -> false
      in
      (* Check the hole in [cong (_ ·_) p] before the endpoints of [p]. *)
      let hole =
        match args with
        | [ Mixfix.Leaf { Parse.form = Parse.Underscore; _ } ] -> true
        | _ -> false
      in
      let function_ =
        match Eval.force e.core expected with Term.VPi _ -> true | _ -> false
      in
      if
        prefix > 0
        && (function_ || e.core.call_inference = Term.Lossy)
        && Expression_relations.binary_method ~hidden:function_ e.core prefix
             op.type_
      then false
      else if leading then (not hole) || needs_instance || not function_
      else
        (not (paths || binary_relation e ctx op.type_value))
        && ((not hole)
            && (e.generalizing = None || e.instance_obligations = [])
           || needs_instance)
  | _ -> true

(* Agda checks [♯ e] against [∞ A] as a fresh definition by copatterns,
   [♭ (♯-n Γ) = e] over the context, in the mutual block of the definition
   being checked. Its clause is guarded by [♭], and [e] is not evaluated
   until the suspension is forced. *)
let rec delay (rules : Expression_context.checker) (e : Session.state) ctx token
    argument expected =
  let inf = Option.get (Session.builtin e "INFINITY") in
  let content =
    match Eval.force e.core expected with
    | Term.VDef (head, [ Term.EApp content; Term.EApp _ ]) when head = inf ->
        let content = Eval.force_operand e.core content in
        content
    | _ -> Session.unsupported e token "♯ where the type ∞ A is not known yet"
  in
  let body = rules.check_argument e ctx argument content in
  e.auxiliaries <- e.auxiliaries + 1;
  let name = Printf.sprintf "♯-%d" e.auxiliaries in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Term.Bind tree)
  in
  let prefix, (body, close_type, arguments) =
    match e.generalizing with
    | Some ({ Session.created = _ :: _; _ } as g) ->
        (g.Session.outer.level, e.hooks.capture_signature e ctx g body)
    | _ -> (ctx.Context.level, (body, Context.close ctx, []))
  in
  let arity = ctx.level + List.length arguments in
  let helper name type_ =
    Session.add_closed_function e name (close_type (Session.quote e ctx type_))
  in
  let forced = helper (name ^ "-♭") content in
  Session.install e forced (bound arity (Term.Body body));
  let delayed = helper name expected in
  Session.install e delayed
    (bound arity
       (Term.Copattern
          { record = inf; fields = Iarray.init 1 (fun _ -> forced) }));
  e.group <- (delayed, token) :: (forced, token) :: e.group;
  Session.signature_reference e ctx delayed prefix arguments

(* After SHARP is bound, [♯_] is the only constructor that a scope names as
   a global. *)
and is_sharp e id =
  match (Term.global e.Session.core id).Term.definition with
  | Term.Constructor _ -> true
  | _ -> false

and infer_tree rules ?(defer_constructor = false) e ctx tree =
  Instances.postponing e @@ fun () ->
  infer_tree_now rules ~defer_constructor e ctx tree

and infer_tree_now rules ~defer_constructor e ctx tree =
  let module Arguments = Expression_arguments in
  let module SynonymTerms = Synonym_terms in
  let token = Operators.tree_token e tree in
  let head, arguments = Arguments.head_of_tree rules e ctx tree in
  match head with
  | Heads.Head_term (Term.Def id, _) when is_sharp e id ->
      Session.unsupported e token "♯ where the type ∞ A is not known yet"
  | Heads.Head_term (term, type_) ->
      let ((term, _) as result) =
        rules.apply_arguments e ctx token term type_ arguments
      in
      check_kan_application e ctx token term;
      result
  | Heads.Head_constructors (ids, reference) -> (
      let choice =
        match ids with
        | [ id ] -> Some id
        | _ -> Heads.constructor_from_arguments e ctx ids arguments
      in
      match choice with
      | Some id ->
          Session.note_global e reference id;
          Session.warn_constructor_use e (Session.Written_use reference) ids id;
          let type_, arguments =
            Heads.constructor_fields ~check:rules.check_argument e ctx id []
              arguments
          in
          rules.apply_arguments e ctx token (Term.Con id) type_ arguments
      | None
        when (defer_constructor || e.Session.defer_local_types)
             && (arguments <> [] || e.shadowing) ->
          (* A use can fix a local or with-bound application's type.
             Inside a let this also applies to a bare constructor. *)
          let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
          let term =
            Heads.postpone_constructor e ctx token
              ~head:(Session.Direct_constructor (Session.Written_use reference))
              ids arguments expected
          in
          (term, expected)
      | None ->
          Session.fail e token
            "ambiguous constructor: its datatype cannot be inferred here")
  | Heads.Head_sort universe ->
      Heads.sort_application ~check:rules.check_tree e ctx token universe
        arguments
  | Heads.Head_synonym (synonym, reference) ->
      SynonymTerms.infer_synonym ~apply:rules.apply_arguments
        ~check:rules.check_argument e ctx tree ~reference synonym arguments
  | Heads.Head_projections candidates ->
      let term, type_, arguments =
        projection_head rules e ctx token candidates arguments None
      in
      rules.apply_arguments e ctx token term type_ arguments

(* The candidate an overloaded projection stands for, as Agda's
   [inferOrCheckProjApp] chooses it: by the type of the first visible
   argument, which is inferred once and then passed on as checked, or
   without one by the expected type. *)
and projection_head rules e ctx token candidates arguments expected =
  let rec split before = function
    | [] -> None
    | ({ Operators.arg_visibility = Term.Explicit; _ } as principal) :: after ->
        Some (List.rev before, principal, after)
    | argument :: after -> split (argument :: before) after
  in
  let projection chosen =
    match Heads.head_of_use e ctx token chosen with
    | Heads.Head_term (term, type_) -> (term, type_)
    | _ -> raise (Term.Internal "an overloaded projection names a definition")
  in
  match (split [] arguments, expected) with
  | None, Some expected -> (
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, body)
        when arguments = []
             && binder.visibility = Term.Explicit
             && (not (binder.irrelevant || binder.erased))
             && Heads.plain_projections e candidates
             &&
             match Eval.force e.core domain with
             | Term.VFlex _ -> true
             | _ -> false ->
          (* A later operand can select the record for a field passed as
             a function. Delay its application to the bound receiver. *)
          let inner = Session.bind e ctx "" binder domain in
          let result =
            Eval.instantiate e.core body (Term.VRigid (ctx.level, []))
          in
          let field = { Parse.first = token; last = token; form = Ident } in
          let term, _ =
            Expression_arguments.postpone_projection ~expected:result e inner
              field candidates (Term.Var 0) domain
          in
          (Term.Lam (binder, term), expected, [])
      | _ ->
          let term, type_ =
            projection
              (Heads.projection_for_expected e ctx token candidates expected)
          in
          (term, type_, arguments))
  | None, None ->
      Heads.refuse_projection e token "it is not applied to a visible argument"
  | Some (before, principal, after), _ -> (
      if
        principal.Operators.arg_binders <> []
        || Option.is_some principal.arg_checker
      then
        Heads.refuse_projection e token
          "the type of its principal argument cannot be inferred";
      let principal_token = Operators.tree_token e principal.arg_tree in
      let term, type_ = infer_tree rules e ctx principal.arg_tree in
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      match (type_, expected) with
      | Term.VFlex _, Some expected
        when before = [] && after = [] && Heads.plain_projections e candidates
        ->
          (* A later occurrence can still fix the principal's record.
             Retain the expected type for trailing hidden arguments. *)
          let field = { Parse.first = token; last = token; form = Ident } in
          let term, type_ =
            Expression_arguments.postpone_projection ~expected e ctx field
              candidates term type_
          in
          (term, type_, [])
      | _ -> (
          let record = Heads.principal_record e ctx token type_ in
          let chosen = Heads.projection_for_record e token candidates record in
          let fn, domain = projection chosen in
          match
            Heads.instance_projection ~check:rules.check_argument e ctx token
              chosen domain term type_ before
          with
          | Some (term, type_) -> (term, type_, after)
          | None ->
              let checked =
                {
                  principal with
                  Operators.arg_checker =
                    Some
                      (fun ctx expected ->
                        Sizes.subtype e ctx principal_token type_ expected;
                        term);
                }
              in
              (fn, domain, before @ (checked :: after))))

and check_tree (rules : Expression_context.checker) ?(as_operand = false) e ctx
    (tree : Parse.expr Mixfix.tree) expected =
  Instances.postponing e @@ fun () ->
  (* A later use of [pack _ prove] can determine the first field.
     Only wait on the direct proof macro marked by [check_operand].
     Replaying the saved tree checks it outside operand planning. *)
  match (tree, e.operand_goal) with
  | ( Mixfix.Leaf ({ form = Parse.Ident; first; _ } as atom),
      Some ((token, Term.App (Term.Con _, arg), _) as operand) )
    when as_operand && token = first
         && (match Eval.force e.core expected with
            | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
            | _ -> false)
         &&
         match Eval.force e.core (Session.eval e ctx arg) with
         | Term.VFlex _ -> true
         | _ -> false ->
      Expression_waiting.postpone_lambda ~operand ~tree e ctx atom expected
  | _ -> (
      match Heads.apply_macro e ctx tree (Some expected) with
      | Some (term, _) -> term
      | None -> check_ordinary_tree rules ~as_operand e ctx tree expected)

and check_ordinary_tree rules ~as_operand e ctx tree expected =
  let module Arguments = Expression_arguments in
  match tree with
  | Mixfix.Leaf
      ({
         form = Parse.Paren ({ form = Parse.Raw_app [ _; _; _ ]; _ } as inner);
         _;
       } as atom)
    when as_operand
         && e.instance_obligations <> []
         && Options.cubical e.options <> `None
         &&
         match Eval.force e.core expected with
         | Term.VFlex _ -> true
         | _ -> false -> (
      match Operators.tree_of e ctx inner with
      | Mixfix.Operator (_, ({ form = Parse.Ident; _ } as op), [ _; arg ]) as
        action
        when Expression_waiting.waits_for_action e ctx expected arg ->
          Expression_waiting.postpone_lambda ~tree:action e ctx op expected
      | _ -> rules.check e ctx atom expected)
  | Mixfix.Section (Mixfix.Before, name, ({ form = Parse.Ident; _ } as op), args)
    when as_operand && e.defer_local_types
         && Options.cubical e.options <> `None
         && waits_for_section ~leading:true e ctx name op args expected ->
      Expression_waiting.postpone_lambda ~tree e ctx op expected
  | Mixfix.Section (Mixfix.After, name, ({ form = Parse.Ident; _ } as op), args)
    when as_operand
         && Options.cubical e.options <> `None
         && waits_for_section ~leading:false e ctx name op args expected ->
      Expression_waiting.postpone_lambda ~tree e ctx op expected
  | Mixfix.Operator
      ( _,
        ({ form = Parse.Ident; _ } as op),
        [
          _;
          ( Mixfix.Section (Mixfix.After, _, _, _)
          | Mixfix.Leaf { form = Parse.Paren { form = Parse.Lambda _; _ }; _ }
          | Mixfix.Leaf { form = Parse.Lambda _; _ } );
        ] )
    when as_operand
         && Options.cubical e.options <> `None
         && Expression_waiting.open_map e ctx expected ->
      Expression_waiting.postpone_lambda ~tree e ctx op expected
  | Mixfix.Operator (_, ({ form = Parse.Ident; _ } as op), [ _; arg ])
    when as_operand
         && Options.cubical e.options <> `None
         && (Expression_waiting.waits_for_relation e ctx arg
            || Expression_waiting.waits_for_action e ctx expected arg) ->
      Expression_waiting.postpone_lambda ~tree e ctx op expected
  | Mixfix.Operator (_, ({ form = Parse.Ident; _ } as op), [ _; _ ])
    when as_operand
         && Options.cubical e.options <> `None
         && Expression_waiting.waits_for_map e ctx expected ->
      Expression_waiting.postpone_lambda ~tree e ctx op expected
  | Mixfix.Apply (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), [ tactic ])
    when Session.text e keyword.first = "unquote"
         &&
         match Eval.force e.Session.core expected with
         | Term.VPi (binder, _, _) -> binder.visibility = Term.Explicit
         | _ -> true ->
      e.hooks.unquote e ctx keyword.first tactic expected
  | Mixfix.Leaf atom
    when match atom.form with Parse.Ident -> false | _ -> true ->
      rules.check e ctx atom expected
  | _ -> (
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, closure)
        when binder.visibility <> Term.Explicit -> (
          let implicit = as_operand && binder.visibility = Term.Implicit in
          let term =
            match tree with
            | (Mixfix.Leaf _ | Mixfix.Section_operand _)
              when implicit && relation_on_hidden_variables e ctx expected -> (
                let head =
                  match tree with
                  | Mixfix.Leaf atom -> Heads.head_of_atom e ctx atom
                  | Mixfix.Section_operand (origin, level) ->
                      Some
                        (Heads.head_of_local e ctx origin.last
                           (ctx.Context.level - level - 1))
                  | _ -> None
                in
                match head with
                | Some (Heads.Head_term (term, type_)) -> (
                    match Eval.force e.core type_ with
                    | Term.VPi (given, _, _)
                      when given.Term.visibility = binder.visibility
                           && given.irrelevant = binder.irrelevant ->
                        if Unify.try_equate e.core ctx.level type_ expected then
                          Some term
                        else
                          specialize_relation e ctx
                            (Operators.tree_token e tree)
                            term type_ expected
                    | _ -> None)
                | _ -> None)
            | Mixfix.Leaf atom when implicit ->
                Expression_relations.hidden_pair_operand e ctx atom expected
            | _ -> None
          in
          match term with
          | Some term -> term
          | None -> (
              let inner = Session.bind e ctx "" binder domain in
              let body =
                (* A dependent composition supplies a hidden parameter
                   before the section's missing operand. Keep the section
                   eligible to wait for the following map. *)
                let section =
                  match tree with
                  | Mixfix.Section (Mixfix.After, _, _, _) -> as_operand
                  | _ -> false
                in
                check_tree rules ~as_operand:section e inner tree
                  (Eval.instantiate e.core closure
                     (Term.VRigid (ctx.level, [])))
              in
              (* A local witness can solve an irrelevant goal when it stays
                 visible under erasure. Contract only after ordinary checking
                 has determined the hidden argument to be this very binder. *)
              match body with
              | Term.App (Term.Var index, argument)
                when e.erasing <> 0 && as_operand
                     && binder.visibility = Term.Implicit
                     && index > 0
                     && (match
                           Eval.force e.core (Session.eval e inner argument)
                         with
                        | Term.VRigid (slot, []) -> slot = ctx.level
                        | _ -> false)
                     && Unify.convertible e.core ctx.level
                          (List.nth ctx.types (index - 1))
                          expected ->
                  Term.Var (index - 1)
              | _ -> Term.Lam (binder, body)))
      | Term.VPi (left_binder, left_type, left_body)
        when match tree with Mixfix.Section_ends _ -> true | _ -> false -> (
          match tree with
          | Mixfix.Section_ends (name, left, right, arguments) -> (
              let left_binder = { left_binder with Term.name = "section" } in
              let left_ctx = Session.bind e ctx "" left_binder left_type in
              let target =
                Eval.instantiate e.core left_body (Term.VRigid (ctx.level, []))
              in
              match Eval.force e.core target with
              | Term.VPi (right_binder, right_type, right_body)
                when right_binder.visibility = Term.Explicit ->
                  let right_binder =
                    { right_binder with Term.name = "section" }
                  in
                  let inner =
                    Session.bind e left_ctx "" right_binder right_type
                  in
                  let expected =
                    Eval.instantiate e.core right_body
                      (Term.VRigid (left_ctx.Context.level, []))
                  in
                  let operands =
                    Operators.section_ends_operands ctx.level left right
                      arguments
                  in
                  Term.Lam
                    ( left_binder,
                      Term.Lam
                        ( right_binder,
                          check_tree rules e inner
                            (Mixfix.Operator (name, left, operands))
                            expected ) )
              | _ ->
                  Session.fail e right.first
                    "this operator section needs a second explicit argument")
          | _ -> raise (Term.Internal "not an operator section"))
      | Term.VPi (binder, domain, closure)
        when match tree with Mixfix.Section_holes _ -> true | _ -> false -> (
          match tree with
          | Mixfix.Section_holes (name, origin, holes, arguments) ->
              let binder = { binder with Term.name = "section" } in
              let inner = Session.bind e ctx "" binder domain in
              Term.Lam
                ( binder,
                  check_tree rules e inner
                    (Operators.section_first_hole ctx.level name origin holes
                       arguments)
                    (Eval.instantiate e.core closure
                       (Term.VRigid (ctx.level, []))) )
          | _ -> raise (Term.Internal "not a section"))
      | Term.VPi (binder, domain, closure)
        when match tree with Mixfix.Section _ -> true | _ -> false -> (
          (* The expected type gives the type of the missing operand, and
             its result type chooses between overloaded constructors.
             In [f ∘_] a hidden binder in that result must scope over the
             application of the missing operand as well. *)
          match tree with
          | Mixfix.Section (side, name, origin, arguments) ->
              let binder = { binder with Term.name = "section" } in
              let inner = Session.bind e ctx "" binder domain in
              Term.Lam
                ( binder,
                  check_tree rules e inner
                    (Mixfix.Operator
                       ( name,
                         origin,
                         Operators.section_operands ctx.level side origin
                           arguments ))
                    (Eval.instantiate e.core closure
                       (Term.VRigid (ctx.level, []))) )
          | _ -> raise (Term.Internal "not a section"))
      | reduced -> (
          let tree = grouped_application e ctx tree reduced in
          let token = Operators.tree_token e tree in
          let head, arguments = Arguments.head_of_tree rules e ctx tree in
          let expected =
            match head with
            | Heads.Head_term _ -> Heads.comparison_family e expected reduced
            | _ -> reduced
          in
          match (head, arguments, tree, expected) with
          | ( Heads.Head_projections _,
              [],
              Mixfix.Leaf ({ form = Parse.Ident; _ } as atom),
              Term.VFlex _ )
            when as_operand && Options.cubical e.options <> `None ->
              (* A later operand can fix the entire function type. Replay
                 without operand planning so a forced retry still checks it. *)
              Expression_waiting.postpone_lambda e ctx atom expected
          | _ ->
              check_application_head rules e ctx tree token head arguments
                expected))

and check_application_head rules (e : Session.state) ctx tree token head
    arguments expected =
  let module Relations = Expression_relations in
  let module SynonymTerms = Synonym_terms in
  match head with
  | Heads.Head_term (Term.Def id, _) when is_sharp e id -> (
      match arguments with
      | [
       ({ Operators.arg_visibility = Term.Explicit; arg_name = None; _ } as
        argument);
      ] ->
          delay rules e ctx token argument expected
      | _ ->
          Session.unsupported e token "♯ without exactly one explicit argument")
  | Heads.Head_constructors (ids, reference) ->
      Heads.check_constructor ~apply:rules.apply_arguments
        ~check:rules.check_argument e ctx token
        ~use:(Session.Written_use reference) ids arguments expected
  | Heads.Head_term (term, type_) ->
      (* [inS] returns a subtype whose partial element depends on the
         argument. Its carrier is already known from an expected [Sub].
         In particular a lambda at a path carrier must bind an interval
         and check the endpoints, even before the face is compared. *)
      let term, type_ =
        match (term, arguments, expected) with
        | Term.Var _, _ :: _, Term.VSort (Term.VUniverse _) ->
            ( term,
              Relations.pending_relation e ctx token type_ arguments expected )
        | ( Term.Def id,
            [
              { Operators.arg_visibility = Term.Explicit; _ };
              { Operators.arg_visibility = Term.Explicit; _ };
            ],
            Term.VDef (data, _) )
          when Options.cubical e.options <> `None
               && Session.builtin e "primHComp" = Some id
               && Option.is_some (Session.datatype_of e data) -> (
            (* Check the sides of a saturated homogeneous composition at
               the known result carrier. In a dependent pair its first
               component can then determine a Glue type for the second
               component before the face variables go out of scope. *)
            match
              Option.map (Eval.force e.core) (Session.type_of e ctx expected)
            with
            | Some (Term.VSort (Term.VUniverse level)) ->
                List.fold_left
                  (fun (term, type_) value ->
                    ( Term.App (term, Session.quote e ctx value),
                      Session.instantiate_pi e type_ value ))
                  (term, type_) [ level; expected ]
            | _ -> (term, type_))
        | ( Term.Def id,
            [
              { Operators.arg_visibility = Term.Explicit; arg_tree = side; _ };
              { Operators.arg_visibility = Term.Explicit; _ };
            ],
            Term.VDef
              ( glue,
                [
                  Term.EApp equiv;
                  Term.EApp family;
                  Term.EApp face;
                  Term.EApp base;
                  Term.EApp lt;
                  Term.EApp la;
                ] ) )
          when Options.cubical e.options <> `None
               && Session.builtin e "prim^glue" = Some id
               && (match side with
                  | Mixfix.Leaf expr -> not (unannotated_lambda expr)
                  | _ -> true)
               &&
               match (Term.global e.core glue).Term.definition with
               | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> true
               | _ -> false ->
            (* A system or a typed side can determine its extent. A plain
               lambda may leave the face unsolved and needs ordinary
               inference, even with a known result type. *)
            let equiv = Eval.force_operand e.core equiv in
            let family = Eval.force_operand e.core family in
            let face = Eval.force_operand e.core face in
            let base = Eval.force_operand e.core base in
            let lt = Eval.force_operand e.core lt in
            let la = Eval.force_operand e.core la in
            List.fold_left
              (fun (term, type_) value ->
                ( Term.App (term, Session.quote e ctx value),
                  Session.instantiate_pi e type_ value ))
              (term, type_)
              [ la; lt; base; face; family; equiv ]
        | ( Term.Def id,
            [ { Operators.arg_visibility = Term.Explicit; _ } ],
            Term.VDef
              (sub, [ _; Term.EApp face; Term.EApp carrier; Term.EApp level ]) )
          when let carrier = Eval.force_operand e.core carrier in
               Options.cubical e.options <> `None
               && Session.builtin e "SUBIN" = Some id
               && Session.builtin e "SUB" = Some sub
               && Option.is_some (Session.path_type e carrier) ->
            let face = Eval.force_operand e.core face in
            let carrier = Eval.force_operand e.core carrier in
            let level = Eval.force_operand e.core level in
            List.fold_left
              (fun (term, type_) value ->
                ( Term.App (term, Session.quote e ctx value),
                  Session.instantiate_pi e type_ value ))
              (term, type_) [ level; carrier; face ]
        | _ -> (term, type_)
      in
      let #(term, type_, arguments, prepared) =
        Relations.prepare_equivalence rules e ctx term type_ arguments
      in
      let arguments =
        match prepared with
        | None -> arguments
        | Some _ -> Relations.with_composition rules e ctx term arguments
      in
      let term =
        Heads.check_application ~check:rules.check_argument
          ~apply:rules.apply_arguments e ctx token term type_ arguments expected
      in
      check_kan_application e ctx token term;
      term
  | Heads.Head_projections candidates ->
      let term, type_, arguments =
        projection_head rules e ctx token candidates arguments (Some expected)
      in
      Heads.check_application ~check:rules.check_argument
        ~apply:rules.apply_arguments e ctx token term type_ arguments expected
  | Heads.Head_sort universe ->
      let term, type_ =
        Heads.sort_application ~check:rules.check_tree e ctx token universe
          arguments
      in
      Sizes.subtype e ctx token type_ expected;
      term
  | Heads.Head_synonym (synonym, reference) ->
      SynonymTerms.check_synonym ~apply:rules.apply_arguments
        ~check:rules.check_argument ~path_boundary e ctx tree ~reference synonym
        arguments expected
