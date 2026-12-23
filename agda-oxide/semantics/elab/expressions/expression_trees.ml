let check_kan_application, path_boundary =
  Expression_boundaries.(check_kan_application, path_boundary)

let grouped_application = Expression_waiting.grouped_application

(* An operand whose type already hides the binder of its expected type. *)
let hidden_operand (e : Session.state) ctx (binder : Term.binder) tree expected
    =
  let relation head =
    match head with
    | Some (Heads.Head_term (term, type_)) -> (
        match Eval.force e.core type_ with
        | Term.VPi (given, _, _)
          when given.Term.visibility = binder.visibility
               && given.irrelevant = binder.irrelevant ->
            if Unify.try_equate e.core ctx.Context.level type_ expected then
              Some term
            else
              Hidden_relations.specialize e ctx
                (Operators.tree_token e tree)
                term type_ expected
        | _ -> None)
    | _ -> None
  in
  match tree with
  | Mixfix.Leaf atom when Hidden_relations.on_hidden_variables e ctx expected ->
      relation (Heads.head_of_atom e ctx atom)
  | Mixfix.Section_operand (origin, level)
    when Hidden_relations.on_hidden_variables e ctx expected ->
      relation
        (Some (Heads.head_of_local e ctx origin.last (ctx.level - level - 1)))
  | Mixfix.Leaf atom ->
      Expression_relations.hidden_pair_operand e ctx atom expected
  | _ -> None

(* A local witness can solve an irrelevant goal when it stays
   visible under erasure. Contract only after ordinary checking
   has determined the hidden argument to be this very binder. *)
let contracted_witness (e : Session.state) (ctx : Session.ctx) inner body
    expected =
  match body with
  | Term.App (Term.Var index, argument)
    when index > 0
         && (match Eval.force e.core (Session.eval e inner argument) with
            | Term.VRigid (slot, []) -> slot = ctx.level
            | _ -> false)
         && Unify.convertible e.core ctx.level
              (List.nth ctx.types (index - 1))
              expected ->
      Some (Term.Var (index - 1))
  | _ -> None

let rec infer_tree rules ?(defer_constructor = false) e ctx tree =
  Instances.postponing e @@ fun () ->
  infer_tree_now rules ~defer_constructor e ctx tree

and infer_tree_now rules ~defer_constructor e ctx tree =
  let module SynonymTerms = Synonym_terms in
  let token = Operators.tree_token e tree in
  let head, arguments = Expression_heads.head_of_tree rules e ctx tree in
  match head with
  | Heads.Head_term (Term.Def id, _) when Delayed_terms.is_sharp e id ->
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
   argument, or without one by the expected type. The result is the head,
   its type and the arguments still to apply it to. *)
and projection_head rules e ctx token candidates arguments expected =
  let rec split before = function
    | [] -> None
    | ({ Operators.arg_visibility = Term.Explicit; _ } as principal) :: after ->
        Some (List.rev before, principal, after)
    | argument :: after -> split (argument :: before) after
  in
  match (split [] arguments, expected) with
  | Some (before, principal, after), _ ->
      projection_of_principal rules e ctx token candidates ~before principal
        ~after expected
  | None, Some expected ->
      projection_of_expected e ctx token candidates arguments expected
  | None, None ->
      Heads.refuse_projection e token "it is not applied to a visible argument"

and chosen_projection e ctx token chosen =
  match Heads.head_of_use e ctx token chosen with
  | Heads.Head_term (term, type_) -> (term, type_)
  | _ -> raise (Term.Internal "an overloaded projection names a definition")

and projection_of_expected e ctx token candidates arguments expected =
  match Eval.force e.Session.core expected with
  | Term.VPi (binder, domain, body)
    when arguments = []
         && binder.visibility = Term.Explicit
         && (not (binder.irrelevant || binder.erased))
         && Heads.plain_projections e candidates
         &&
         match Eval.force e.core domain with Term.VFlex _ -> true | _ -> false
    ->
      (* A later operand can select the record for a field passed as
         a function. Delay its application to the bound receiver. *)
      let inner = Session.bind e ctx "" binder domain in
      let result =
        Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, []))
      in
      let field = { Parse.first = token; last = token; form = Ident } in
      let term, _ =
        Expression_arguments.postpone_projection ~expected:result e inner field
          candidates (Term.Var 0) domain
      in
      (Term.Lam (binder, term), expected, [])
  | _ ->
      let term, type_ =
        chosen_projection e ctx token
          (Heads.projection_for_expected e ctx token candidates expected)
      in
      (term, type_, arguments)

(* The principal argument is inferred once and then passed on as checked. *)
and projection_of_principal rules e ctx token candidates ~before principal
    ~after expected =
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
    when before = [] && after = [] && Heads.plain_projections e candidates ->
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
      let head, head_type = chosen_projection e ctx token chosen in
      match
        Heads.instance_projection ~check:rules.check_argument e ctx token chosen
          head_type term type_ before
      with
      | Some (term, type_) -> (term, type_, after)
      | None ->
          let check_principal ctx expected =
            Sizes.subtype e ctx principal_token type_ expected;
            term
          in
          let checked = { principal with arg_checker = Some check_principal } in
          (head, head_type, before @ (checked :: after)))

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
  let waiting =
    if as_operand then Section_waits.waiting_operand e ctx tree expected
    else None
  in
  match (waiting, tree) with
  | Some (op, tree), _ ->
      Expression_waiting.postpone_lambda ~tree e ctx op expected
  | ( None,
      Mixfix.Apply
        (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), [ tactic ]) )
    when Session.text e keyword.first = "unquote"
         &&
         match Eval.force e.Session.core expected with
         | Term.VPi (binder, _, _) -> binder.visibility = Term.Explicit
         | _ -> true ->
      e.hooks.unquote e ctx keyword.first tactic expected
  | None, Mixfix.Leaf atom
    when match atom.form with Parse.Ident -> false | _ -> true ->
      rules.check e ctx atom expected
  | None, _ -> (
      match (Eval.force e.core expected, tree) with
      | Term.VPi (binder, domain, closure), _
        when binder.visibility <> Term.Explicit ->
          check_under_hidden rules ~as_operand e ctx tree expected binder domain
            closure
      | ( Term.VPi (binder, domain, closure),
          Mixfix.Section_ends (name, left, right, arguments) ) ->
          under_operand e ctx binder domain closure (fun left_ctx target ->
              match Eval.force e.core target with
              | Term.VPi (binder, domain, closure)
                when binder.visibility = Term.Explicit ->
                  under_operand e left_ctx binder domain closure
                    (fun inner expected ->
                      let operands =
                        Operators.section_ends_operands ctx.level left right
                          arguments
                      in
                      check_tree rules e inner
                        (Mixfix.Operator (name, left, operands))
                        expected)
              | _ ->
                  Session.fail e right.first
                    "this operator section needs a second explicit argument")
      | ( Term.VPi (binder, domain, closure),
          Mixfix.Section_holes (name, origin, holes, arguments) ) ->
          under_operand e ctx binder domain closure (fun inner expected ->
              let tree =
                Operators.section_first_hole ctx.level name origin holes
                  arguments
              in
              check_tree rules e inner tree expected)
      | ( Term.VPi (binder, domain, closure),
          Mixfix.Section (side, name, origin, arguments) ) ->
          (* The expected type gives the type of the missing operand, and
             its result type chooses between overloaded constructors.
             In [f ∘_] a hidden binder in that result must scope over the
             application of the missing operand as well. *)
          under_operand e ctx binder domain closure (fun inner expected ->
              let operands =
                Operators.section_operands ctx.level side origin arguments
              in
              check_tree rules e inner
                (Mixfix.Operator (name, origin, operands))
                expected)
      | reduced, _ ->
          check_application rules ~as_operand e ctx tree ~expected reduced)

(* Bind the missing operand of a section, and check its body there. *)
and under_operand e (ctx : Session.ctx) binder domain closure (check @ local) =
  let binder = { binder with Term.name = "section" } in
  let inner = Session.bind e ctx "" binder domain in
  let expected =
    Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
  in
  Term.Lam (binder, check inner expected)

(* Check against a type that starts with a hidden binder. *)
and check_under_hidden rules ~as_operand e (ctx : Session.ctx) tree expected
    binder domain closure =
  let implicit = as_operand && binder.visibility = Term.Implicit in
  let operand =
    if implicit then hidden_operand e ctx binder tree expected else None
  in
  match operand with
  | Some term -> term
  | None -> (
      let inner = Session.bind e ctx "" binder domain in
      (* A dependent composition supplies a hidden parameter
         before the section's missing operand. Keep the section
         eligible to wait for the following map. *)
      let as_operand =
        match tree with
        | Mixfix.Section (Mixfix.After, _, _, _) -> as_operand
        | _ -> false
      in
      let codomain =
        Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
      in
      let body = check_tree rules ~as_operand e inner tree codomain in
      let contracted =
        if e.erasing <> 0 && implicit then
          contracted_witness e ctx inner body expected
        else None
      in
      match contracted with
      | Some witness -> witness
      | None -> Term.Lam (binder, body))

(* Check a head and its arguments. [reduced] is the value of [expected]. *)
and check_application rules ~as_operand e ctx tree ~expected reduced =
  let tree = grouped_application e ctx tree reduced in
  let token = Operators.tree_token e tree in
  let head, arguments = Expression_heads.head_of_tree rules e ctx tree in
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
  | _ -> check_application_head rules e ctx tree token head arguments expected

and check_application_head rules (e : Session.state) ctx tree token head
    arguments expected =
  let module Relations = Expression_relations in
  let module SynonymTerms = Synonym_terms in
  match head with
  | Heads.Head_term (Term.Def id, _) when Delayed_terms.is_sharp e id -> (
      match arguments with
      | [
       ({ Operators.arg_visibility = Term.Explicit; arg_name = None; _ } as
        argument);
      ] ->
          Delayed_terms.delay rules e ctx token argument expected
      | _ ->
          Session.unsupported e token "♯ without exactly one explicit argument")
  | Heads.Head_constructors (ids, reference) ->
      Heads.check_constructor ~apply:rules.apply_arguments
        ~check:rules.check_argument e ctx token
        ~use:(Session.Written_use reference) ids arguments expected
  | Heads.Head_term (term, type_) ->
      let term, type_ =
        Known_carriers.apply e ctx token term type_ arguments expected
      in
      let #(term, type_, arguments, prepared) =
        Expression_equivalences.prepare_equivalence rules e ctx term type_
          arguments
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
