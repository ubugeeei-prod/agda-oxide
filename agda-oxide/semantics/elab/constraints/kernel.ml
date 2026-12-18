(* A checker for elaborated core terms. With-abstraction rewrites types
   syntactically, so its result is checked again before it is trusted. *)

exception Ill_typed of string
exception Unsolved_metavariable

(* A non-dependent codomain never reads its argument. Evaluating every
   argument of a spine would re-evaluate each subterm once per enclosing
   application, which is quadratic in the depth of a normalized type. *)
let unobserved = Term.VLit (Term.Nat 0)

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
  | Term.Lit (Term.Nat _ | Term.Wide_nat _) -> (
      match Session.builtin e "NATURAL" with
      | Some nat -> Term.VDef (nat, [])
      | None ->
          raise (Ill_typed "a natural literal without the NATURAL builtin"))
  | Term.Lit (Term.Text _) -> (
      match Session.builtin e "STRING" with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Ill_typed "a string literal without the STRING builtin"))
  | Term.Lit (Term.Character _) -> (
      match Session.builtin e "CHAR" with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Ill_typed "a character literal without the CHAR builtin")
      )
  | Term.Lit (Term.Float _) -> (
      match Session.builtin e "FLOAT" with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Ill_typed "a float literal without the FLOAT builtin"))
  | Term.Lit (Term.Word _) -> (
      match Session.builtin e "WORD64" with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Ill_typed "a word literal without the WORD64 builtin"))
  | Term.Lit (Term.Name _) -> (
      match Session.builtin e "QNAME" with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Ill_typed "a name literal without the QNAME builtin"))
  | Term.Lit (Term.Metavariable _) -> (
      match Session.builtin e "AGDAMETA" with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Ill_typed "a metavariable literal without AGDAMETA"))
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
      let _, family, x, y = Option.get (Session.path_type e expected) in
      let builtin_value name =
        match Session.builtin e name with
        | Some id -> Term.VDef (id, [])
        | None -> raise (Ill_typed "a path type without the interval")
      in
      core_check e
        (Session.bind e ctx "" binder (builtin_value "INTERVAL"))
        body
        (Eval.apply e.core family (Term.VRigid (ctx.level, [])));
      List.iter
        (fun (name, endpoint) ->
          let actual =
            Eval.eval e.core
              ({ Term.operand_raw = builtin_value name } :: ctx.env)
              body
          in
          if not (Unify.convertible e.core ctx.level actual endpoint) then
            raise (Ill_typed "a path lambda does not have its endpoints"))
        [ ("IZERO", x); ("IONE", y) ]
  | _ -> (
      let head, arguments = Term.spine_view [] term in
      let agree inferred =
        try
          if Option.is_some (Sizes.size_type e expected) then
            Sizes.coerce_size e ctx (Term.origin e.core)
              (lazy (Session.eval e ctx term))
              inferred expected
          else if Options.cumulativity e.options then
            Sizes.leq_type e ctx (Term.origin e.core) inferred expected
          else
            Unify.equate_types e.core
              ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
              ctx.level inferred expected
        with Term.Mismatch ->
          raise
            (Ill_typed
               (Printf.sprintf "%s !=< %s"
                  (Session.show e ctx inferred)
                  (Session.show e ctx expected)))
      in
      match (head, expected) with
      | Term.Con constructor, Term.VDef (data, spine)
        when (Session.constructor_of e constructor).Term.datatype = data ->
          let info = Session.constructor_of e constructor in
          let parameters =
            Context.take info.Term.parameters
              (Session.arguments_of_spine e spine)
          in
          let type_ =
            List.fold_left (Session.instantiate_pi e)
              (Term.global e.core constructor).Term.type_value parameters
          in
          agree
            (List.fold_left
               (fun type_ argument ->
                 match Eval.force e.core type_ with
                 | Term.VPi (_, domain, closure) ->
                     core_check e ctx argument domain;
                     Eval.instantiate e.core closure
                       (Session.eval e ctx argument)
                 | _ -> raise (Ill_typed "too many constructor arguments"))
               type_ arguments)
      | Term.Con constructor, (Term.VPi _ | Term.VDef _) -> (
          (* A constructor that is not fully applied: its parameters are those
             of the datatype the expected function type ends in. *)
          let info = Session.constructor_of e constructor in
          let rec result level type_ =
            Term.tick e.core;
            match Eval.force e.core type_ with
            | Term.VPi (_, _, closure) ->
                result (level + 1)
                  (Eval.instantiate e.core closure (Term.VRigid (level, [])))
            | Term.VDef (data, spine) when data = info.Term.datatype ->
                Some
                  (Context.take info.parameters
                     (Session.arguments_of_spine e spine))
            | path when Session.Ids.mem e.session.higher_inductive info.datatype
              -> (
                match Session.path_type e path with
                | Some (_, family, _, _) ->
                    result (level + 1)
                      (Eval.apply e.core family (Term.VRigid (level, [])))
                | None -> None)
            | _ -> None
          in
          match result ctx.level expected with
          | Some parameters ->
              let type_ =
                List.fold_left (Session.instantiate_pi e)
                  (Term.global e.core constructor).Term.type_value parameters
              in
              agree
                (List.fold_left
                   (fun type_ argument ->
                     match Eval.force e.core type_ with
                     | Term.VPi (_, domain, closure) ->
                         core_check e ctx argument domain;
                         Eval.instantiate e.core closure
                           (Session.eval e ctx argument)
                     | _ -> raise (Ill_typed "too many constructor arguments"))
                   type_ arguments)
          | None ->
              raise
                (Ill_typed
                   (Session.show_term e ctx term
                   ^ " does not have the type "
                   ^ Session.show e ctx expected)))
      | Term.Con _, _ ->
          raise
            (Ill_typed
               (Session.show_term e ctx term
               ^ " does not have the type "
               ^ Session.show e ctx expected))
      | Term.Meta _, _ -> ()
      | Term.Def id, _ when id = Term.erased -> ()
      | _ -> agree (core_infer e ctx term))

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
