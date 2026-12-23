(* Terms that the type-checking monad returns to a metaprogram. They keep
   their checked applications, so a term is quoted only when nothing in it
   would have to be reduced or invented. *)

(* A helper that the elaborator lifted out of a lambda has no name that Agda
   would show. *)
let lifted_lambda core id =
  String.starts_with ~prefix:"λ-"
    (Term.short_name (Term.global core id).Term.name)

(* The arguments of [head] that the reflector shows: with [operand], the
   record parameters of a projection are left out. *)
let shown_arguments ~operand e head arguments =
  match head with
  | Term.Def id when operand && Session.Ids.mem e.Session.session.fields id ->
      let record, _ = Session.Ids.find e.session.fields id in
      Context.drop (Term.datatype_info e.core record).Term.parameters arguments
  | _ -> arguments

let representable ~operand ~parameter e term =
  let core = e.Session.core in
  let path_apply = Session.builtin e "PATHAPPLY" in
  let rec check term =
    Term.tick core;
    match term with
    | Term.Def id ->
        id <> Term.erased && Some id <> path_apply
        && not (lifted_lambda core id)
    (* Agda 2.8.0 quotes a word literal with the constructor for naturals. *)
    | Term.Meta _ | Term.Lit (Term.Word _) -> false
    (* The ordinary reflector reduces redexes. TC needs the checked
       application structure before evaluation can erase it. *)
    | Term.Lam (_, body) -> check body
    | Term.App _ -> (
        let head, arguments = Term.spine_view [] term in
        let shown = shown_arguments ~operand e head arguments in
        match head with
        | Term.Meta meta -> parameter meta arguments
        | Term.Lam _ | Term.Pi _ | Term.Lit _ | Term.Sort _ -> false
        | _ -> check head && List.for_all check shown)
    | Term.Pi (_, domain, codomain) -> check domain && check codomain
    | Term.Proj (record, _, projection) ->
        Session.Ids.mem e.session.fields projection && check record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        check level
    | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Sort _ -> true
  in
  check term

let reflect_tc_term ?(operand = false) ?(parameter = fun _ _ -> false) e ctx
    (kit : Quotation_kit.kit) term type_ =
  if representable ~operand ~parameter e term then
    let expected =
      match term with Term.Lam _ -> Some (Lazy.force type_) | _ -> None
    in
    Some
      (Term_quotation.reflect e
         { kit with outer = ctx.Context.level }
         ctx term expected)
  else None

(* A definition with a plain clause, which can reduce even before all its
   arguments arrive. *)
let plain_clause core id =
  match (Term.global core id).Term.definition with
  | Term.Function
      { Term.tree = Some (Term.Bind _ as tree); Term.builtin = None; _ }
    when Term.rewrite_rules_for core id = [] ->
      Some tree
  | _ -> None

let rec normal_form core level value =
  Term.enter core;
  let result =
    match Eval.force core value with
    | Term.VLam (binder, closure) ->
        let body = Eval.instantiate core closure (Term.VRigid (level, [])) in
        Term.Lam (binder, normal_form core (level + 1) body)
    | Term.VDef (id, spine) -> (
        let expanded =
          Option.bind (plain_clause core id) (fun tree ->
              supply core level [] (Term.global core id).Term.type_value tree
                (List.rev spine))
        in
        match expanded with
        | Some term -> term
        | None -> Eval.quote core level value)
    | _ -> Eval.quote core level value
  in
  core.Term.depth <- core.Term.depth - 1;
  result

(* Bind the arguments at hand, stopping at any unresolved match. *)
and supply core level env type_ tree arguments =
  Term.tick core;
  match (tree, arguments) with
  | Term.Bind next, Term.EApp argument :: rest -> (
      match Eval.force core type_ with
      | Term.VPi (_, _, closure) ->
          let type_ =
            Eval.instantiate core closure (Eval.force_operand core argument)
          in
          supply core level (argument :: env) type_ next rest
      | _ -> None)
  | Term.Bind _, [] -> expand core level env type_ tree
  | _ -> None

(* Abstract the binders that no argument supplies, as the checked type
   names them. *)
and expand core level env type_ = function
  | Term.Bind next -> (
      Term.tick core;
      match Eval.force core type_ with
      | Term.VPi (binder, _, closure) ->
          Term.enter core;
          let variable = Term.VRigid (level, []) in
          let body =
            expand core (level + 1)
              ({ Term.operand_raw = variable } :: env)
              (Eval.instantiate core closure variable)
              next
          in
          core.Term.depth <- core.Term.depth - 1;
          Option.map (fun body -> Term.Lam (binder, body)) body
      | _ -> None)
  | Term.Body body -> Some (normal_form core level (Eval.eval core env body))
  | _ -> None

(* TC normalisation keeps lambdas. Ordinary quotation and conversion keep
   the application of a definition that waits for arguments. *)
let reflect_normal_form e ctx kit value type_ =
  let normal = normal_form e.Session.core ctx.Context.level value in
  reflect_tc_term e ctx kit normal type_
