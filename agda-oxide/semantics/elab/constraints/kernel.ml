(* A checker for elaborated core terms. With-abstraction rewrites types
   syntactically, so its result is checked again before it is trusted. *)

exception Ill_typed of string
exception Unsolved_metavariable

(* A non-dependent codomain never reads its argument. Evaluating every
   argument of a spine would re-evaluate each subterm once per enclosing
   application, which is quadratic in the depth of a normalized type. *)
let unobserved = Term.VLit (Term.Nat 0)

(* The type of a literal, which its builtin must provide. *)
let literal_type e literal =
  let builtin, missing =
    match literal with
    | Term.Nat _ | Term.Wide_nat _ ->
        ("NATURAL", "a natural literal without the NATURAL builtin")
    | Term.Text _ -> ("STRING", "a string literal without the STRING builtin")
    | Term.Character _ ->
        ("CHAR", "a character literal without the CHAR builtin")
    | Term.Float _ -> ("FLOAT", "a float literal without the FLOAT builtin")
    | Term.Word _ -> ("WORD64", "a word literal without the WORD64 builtin")
    | Term.Name _ -> ("QNAME", "a name literal without the QNAME builtin")
    | Term.Metavariable _ ->
        ("AGDAMETA", "a metavariable literal without AGDAMETA")
  in
  match Session.builtin e builtin with
  | Some id -> Term.VDef (id, [])
  | None -> raise (Ill_typed missing)

let interval_value e name =
  match Session.builtin e name with
  | Some id -> Term.VDef (id, [])
  | None -> raise (Ill_typed "a path type without the interval")

(* Compare the type inferred for [term] with the expected one. *)
let agree e ctx term ~expected inferred =
  let core = e.Session.core in
  try
    if Option.is_some (Sizes.size_type e expected) then
      Sizes.coerce_size e ctx (Term.origin core)
        (lazy (Session.eval e ctx term))
        inferred expected
    else if Options.cumulativity e.options then
      Sizes.leq_type e ctx (Term.origin core) inferred expected
    else
      Unify.equate_types core
        ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
        ctx.Context.level inferred expected
  with Term.Mismatch ->
    raise
      (Ill_typed
         (Printf.sprintf "%s !=< %s"
            (Session.show e ctx inferred)
            (Session.show e ctx expected)))

let refuse_constructor e ctx term expected =
  raise
    (Ill_typed
       (Session.show_term e ctx term
       ^ " does not have the type "
       ^ Session.show e ctx expected))

(* The parameters of a constructor that is not fully applied: those of the
   datatype the expected function type ends in. *)
let rec result_parameters e (info : Term.constructor) level type_ =
  let core = e.Session.core in
  Term.tick core;
  match Eval.force core type_ with
  | Term.VPi (_, _, closure) ->
      result_parameters e info (level + 1)
        (Eval.instantiate core closure (Term.VRigid (level, [])))
  | Term.VDef (data, spine) when data = info.datatype ->
      Some (Context.take info.parameters (Session.arguments_of_spine e spine))
  | path when Session.Ids.mem e.session.higher_inductive info.datatype -> (
      match Session.path_type e path with
      | Some (_, family, _, _) ->
          result_parameters e info (level + 1)
            (Eval.apply core family (Term.VRigid (level, [])))
      | None -> None)
  | _ -> None

let rec core_infer e ctx term =
  match term with
  | Term.Var index ->
      if index < 0 || index >= ctx.Context.level then
        raise (Ill_typed "unbound variable");
      List.nth ctx.types index
  | Term.Def id -> (Term.global e.Session.core id).Term.type_value
  | Term.App _ -> (
      let head, arguments = Term.spine_view [] term in
      match head with
      | Term.Con _ -> raise (Ill_typed "a constructor needs an expected type")
      | _ ->
          List.fold_left
            (fun type_ argument ->
              match Eval.force e.core type_ with
              | Term.VPi (_, domain, closure) ->
                  core_check e ctx argument domain;
                  Eval.instantiate e.core closure
                    (if Term.free_in 0 closure.Term.body then
                       Session.eval e ctx argument
                     else unobserved)
              | other ->
                  raise
                    (Ill_typed
                       (Session.show e ctx other
                      ^ " is applied but is not a function type")))
            (core_infer e ctx head) arguments)
  | Term.Pi (binder, domain, codomain) -> (
      let domain_sort = infer_sort e ctx domain in
      let inner = Session.bind e ctx "" binder (Session.eval e ctx domain) in
      let codomain_sort = infer_sort e inner codomain in
      try Term.VSort (Unify.pi_sort e.core ctx.level domain_sort codomain_sort)
      with Term.Invalid_function_sort ->
        raise
          (Ill_typed (Metas.function_sort_error e ctx domain_sort codomain_sort))
      )
  | Term.Sort (Term.Universe level | Term.Proposition level) ->
      core_check e ctx level (Term.VDef (Term.level_type, []));
      Term.VSort
        (Term.VUniverse (Eval.level_successor e.core (Session.eval e ctx level)))
  | Term.Sort (Term.Omega level | Term.Proposition_omega level) ->
      Term.VSort (Term.VOmega (level + 1))
  | Term.Sort (Term.Strict level) ->
      core_check e ctx level (Term.VDef (Term.level_type, []));
      Term.VSort
        (Term.VStrict (Eval.level_successor e.core (Session.eval e ctx level)))
  | Term.Sort (Term.Strict_omega level) ->
      Term.VSort (Term.VStrict_omega (level + 1))
  | Term.Sort Term.Size_universe ->
      Term.VSort (Unify.successor_sort e.core Term.VSize_universe)
  | Term.Sort Term.Interval_universe ->
      Term.VSort (Unify.successor_sort e.core Term.VInterval_universe)
  | Term.Sort Term.Level_universe ->
      Term.VSort (Unify.successor_sort e.core Term.VLevel_universe)
  | Term.Lit literal -> literal_type e literal
  | Term.Proj (record, field, projection) -> (
      let record_type = core_infer e ctx record in
      match
        Session.spine_type e record_type
          (Session.eval e ctx record)
          [ Term.EProj (field, projection) ]
      with
      | Some type_ -> type_
      | None ->
          raise (Ill_typed "a projection from a value that is not a record"))
  | Term.Meta _ -> raise Unsolved_metavariable
  | Term.Lam _ | Term.Con _ ->
      raise (Ill_typed "this term needs an expected type")

and infer_sort e ctx term =
  match Eval.force e.Session.core (core_infer e ctx term) with
  | Term.VSort sort -> sort
  | other -> raise (Ill_typed (Session.show e ctx other ^ " is not a sort"))

and core_check e ctx term expected =
  let expected = Eval.force e.Session.core expected in
  match (term, expected) with
  | Term.Lam (_, body), Term.VPi (binder, domain, closure) ->
      core_check e
        (Session.bind e ctx "" binder domain)
        body
        (Eval.instantiate e.core closure (Term.VRigid (ctx.Context.level, [])))
  | Term.Lam (binder, body), expected when Session.path_type e expected <> None
    ->
      check_path_lambda e ctx binder body
        (Option.get (Session.path_type e expected))
  | _ -> (
      let head, arguments = Term.spine_view [] term in
      match (head, expected) with
      | Term.Con id, _ -> check_constructor e ctx term id arguments expected
      | Term.Meta _, _ -> ()
      | Term.Def id, _ when id = Term.erased -> ()
      | _ -> agree e ctx term ~expected (core_infer e ctx term))

and check_path_lambda e ctx binder body (_, family, x, y) =
  let core = e.Session.core in
  core_check e
    (Session.bind e ctx "" binder (interval_value e "INTERVAL"))
    body
    (Eval.apply core family (Term.VRigid (ctx.Context.level, [])));
  let check_endpoint name endpoint =
    let env = { Term.operand_raw = interval_value e name } :: ctx.env in
    if not (Unify.convertible core ctx.level (Eval.eval core env body) endpoint)
    then raise (Ill_typed "a path lambda does not have its endpoints")
  in
  check_endpoint "IZERO" x;
  check_endpoint "IONE" y

and check_constructor e ctx term id arguments expected =
  let info = Session.constructor_of e id in
  let parameters =
    match expected with
    | Term.VDef (data, spine) when info.Term.datatype = data ->
        Some (Context.take info.parameters (Session.arguments_of_spine e spine))
    | Term.VPi _ | Term.VDef _ ->
        result_parameters e info ctx.Context.level expected
    | _ -> None
  in
  let apply type_ argument =
    match Eval.force e.core type_ with
    | Term.VPi (_, domain, closure) ->
        core_check e ctx argument domain;
        Eval.instantiate e.core closure (Session.eval e ctx argument)
    | _ -> raise (Ill_typed "too many constructor arguments")
  in
  match parameters with
  | None -> refuse_constructor e ctx term expected
  | Some parameters ->
      let type_ =
        List.fold_left (Session.instantiate_pi e)
          (Term.global e.core id).Term.type_value parameters
      in
      agree e ctx term ~expected (List.fold_left apply type_ arguments)

let core_sort e ctx term =
  try infer_sort e ctx term
  with Unsolved_metavariable -> raise (Ill_typed "an unsolved metavariable")

let sort_is_known e ctx term =
  match infer_sort e ctx term with
  | _ -> true
  | exception Unsolved_metavariable -> false

let verify e ctx term expected =
  let depth = Term.depth e.Session.core in
  try
    core_check e ctx term expected;
    true
  with Ill_typed _ | Term.Internal _ | Unsolved_metavariable ->
    Term.restore_depth e.core depth;
    false
