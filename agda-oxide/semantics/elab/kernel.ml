(* A checker for elaborated core terms. With-abstraction rewrites types
   syntactically, so its result is checked again before it is trusted. *)

exception Ill_typed of string
exception Unsolved_metavariable

let rec core_infer e ctx term =
  match term with
  | Core.Var index ->
      if index < 0 || index >= ctx.Context.level then
        raise (Ill_typed "unbound variable");
      List.nth ctx.types index
  | Core.Def id -> (Core.global e.Session.core id).Core.type_value
  | Core.App _ -> (
      let head, arguments = Core.spine_view [] term in
      match head with
      | Core.Con _ -> raise (Ill_typed "a constructor needs an expected type")
      | _ ->
          List.fold_left
            (fun type_ argument ->
              match Core.force e.core type_ with
              | Core.VPi (_, domain, closure) ->
                  core_check e ctx argument domain;
                  Core.instantiate e.core closure (Session.eval e ctx argument)
              | other ->
                  raise
                    (Ill_typed
                       (Session.show e ctx other
                      ^ " is applied but is not a function type")))
            (core_infer e ctx head) arguments)
  | Core.Pi (binder, domain, codomain) -> (
      let domain_sort = infer_sort e ctx domain in
      let inner = Session.bind e ctx "" binder (Session.eval e ctx domain) in
      let codomain_sort = infer_sort e inner codomain in
      try Core.VSort (Core.pi_sort e.core ctx.level domain_sort codomain_sort)
      with Core.Invalid_function_sort ->
        raise
          (Ill_typed (Metas.function_sort_error e ctx domain_sort codomain_sort))
      )
  | Core.Sort (Core.Universe level | Core.Proposition level) ->
      core_check e ctx level (Core.VDef (Core.level_type, []));
      Core.VSort
        (Core.VUniverse (Core.level_successor e.core (Session.eval e ctx level)))
  | Core.Sort (Core.Omega level | Core.Proposition_omega level) ->
      Core.VSort (Core.VOmega (level + 1))
  | Core.Sort (Core.Strict level) ->
      core_check e ctx level (Core.VDef (Core.level_type, []));
      Core.VSort
        (Core.VStrict (Core.level_successor e.core (Session.eval e ctx level)))
  | Core.Sort (Core.Strict_omega level) ->
      Core.VSort (Core.VStrict_omega (level + 1))
  | Core.Sort Core.Size_universe ->
      Core.VSort (Core.successor_sort e.core Core.VSize_universe)
  | Core.Sort Core.Interval_universe ->
      Core.VSort (Core.successor_sort e.core Core.VInterval_universe)
  | Core.Sort Core.Level_universe ->
      Core.VSort (Core.successor_sort e.core Core.VLevel_universe)
  | Core.Lit (Core.Nat _ | Core.Wide_nat _) -> (
      match Session.builtin e "NATURAL" with
      | Some nat -> Core.VDef (nat, [])
      | None ->
          raise (Ill_typed "a natural literal without the NATURAL builtin"))
  | Core.Lit (Core.Text _) -> (
      match Session.builtin e "STRING" with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Ill_typed "a string literal without the STRING builtin"))
  | Core.Lit (Core.Character _) -> (
      match Session.builtin e "CHAR" with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Ill_typed "a character literal without the CHAR builtin")
      )
  | Core.Lit (Core.Float _) -> (
      match Session.builtin e "FLOAT" with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Ill_typed "a float literal without the FLOAT builtin"))
  | Core.Lit (Core.Word _) -> (
      match Session.builtin e "WORD64" with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Ill_typed "a word literal without the WORD64 builtin"))
  | Core.Lit (Core.Name _) -> (
      match Session.builtin e "QNAME" with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Ill_typed "a name literal without the QNAME builtin"))
  | Core.Lit (Core.Metavariable _) -> (
      match Session.builtin e "AGDAMETA" with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Ill_typed "a metavariable literal without AGDAMETA"))
  | Core.Proj (record, field, projection) -> (
      let record_type = core_infer e ctx record in
      match
        Session.spine_type e record_type
          (Session.eval e ctx record)
          [ Core.EProj (field, projection) ]
      with
      | Some type_ -> type_
      | None ->
          raise (Ill_typed "a projection from a value that is not a record"))
  | Core.Meta _ -> raise Unsolved_metavariable
  | Core.Lam _ | Core.Con _ ->
      raise (Ill_typed "this term needs an expected type")

and infer_sort e ctx term =
  match Core.force e.Session.core (core_infer e ctx term) with
  | Core.VSort sort -> sort
  | other -> raise (Ill_typed (Session.show e ctx other ^ " is not a sort"))

and core_check e ctx term expected =
  let expected = Core.force e.Session.core expected in
  match (term, expected) with
  | Core.Lam (_, body), Core.VPi (binder, domain, closure) ->
      core_check e
        (Session.bind e ctx "" binder domain)
        body
        (Core.instantiate e.core closure (Core.VRigid (ctx.Context.level, [])))
  | Core.Lam (binder, body), expected when Session.path_type e expected <> None
    ->
      let _, family, x, y = Option.get (Session.path_type e expected) in
      let builtin_value name =
        match Session.builtin e name with
        | Some id -> Core.VDef (id, [])
        | None -> raise (Ill_typed "a path type without the interval")
      in
      core_check e
        (Session.bind e ctx "" binder (builtin_value "INTERVAL"))
        body
        (Core.apply e.core family (Core.VRigid (ctx.level, [])));
      List.iter
        (fun (name, endpoint) ->
          let actual =
            Core.eval e.core
              ({ Core.operand_raw = builtin_value name } :: ctx.env)
              body
          in
          if not (Core.convertible e.core ctx.level actual endpoint) then
            raise (Ill_typed "a path lambda does not have its endpoints"))
        [ ("IZERO", x); ("IONE", y) ]
  | _ -> (
      let head, arguments = Core.spine_view [] term in
      let agree inferred =
        try
          if Options.cumulativity e.options then
            Sizes.leq_type e ctx (Core.origin e.core) inferred expected
          else
            Core.equate_types e.core
              ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
              ctx.level inferred expected
        with Core.Mismatch ->
          raise
            (Ill_typed
               (Printf.sprintf "%s !=< %s"
                  (Session.show e ctx inferred)
                  (Session.show e ctx expected)))
      in
      match (head, expected) with
      | Core.Con constructor, Core.VDef (data, spine)
        when (Session.constructor_of e constructor).Core.datatype = data ->
          let info = Session.constructor_of e constructor in
          let parameters =
            Context.take info.Core.parameters
              (Session.arguments_of_spine e spine)
          in
          let type_ =
            List.fold_left (Session.instantiate_pi e)
              (Core.global e.core constructor).Core.type_value parameters
          in
          agree
            (List.fold_left
               (fun type_ argument ->
                 match Core.force e.core type_ with
                 | Core.VPi (_, domain, closure) ->
                     core_check e ctx argument domain;
                     Core.instantiate e.core closure
                       (Session.eval e ctx argument)
                 | _ -> raise (Ill_typed "too many constructor arguments"))
               type_ arguments)
      | Core.Con constructor, (Core.VPi _ | Core.VDef _) -> (
          (* A constructor that is not fully applied: its parameters are those
             of the datatype the expected function type ends in. *)
          let info = Session.constructor_of e constructor in
          let rec result level type_ =
            Core.tick e.core;
            match Core.force e.core type_ with
            | Core.VPi (_, _, closure) ->
                result (level + 1)
                  (Core.instantiate e.core closure (Core.VRigid (level, [])))
            | Core.VDef (data, spine) when data = info.Core.datatype ->
                Some
                  (Context.take info.parameters
                     (Session.arguments_of_spine e spine))
            | path when Session.Ids.mem e.session.higher_inductive info.datatype
              -> (
                match Session.path_type e path with
                | Some (_, family, _, _) ->
                    result (level + 1)
                      (Core.apply e.core family (Core.VRigid (level, [])))
                | None -> None)
            | _ -> None
          in
          match result ctx.level expected with
          | Some parameters ->
              let type_ =
                List.fold_left (Session.instantiate_pi e)
                  (Core.global e.core constructor).Core.type_value parameters
              in
              agree
                (List.fold_left
                   (fun type_ argument ->
                     match Core.force e.core type_ with
                     | Core.VPi (_, domain, closure) ->
                         core_check e ctx argument domain;
                         Core.instantiate e.core closure
                           (Session.eval e ctx argument)
                     | _ -> raise (Ill_typed "too many constructor arguments"))
                   type_ arguments)
          | None ->
              raise
                (Ill_typed
                   (Session.show_term e ctx term
                   ^ " does not have the type "
                   ^ Session.show e ctx expected)))
      | Core.Con _, _ ->
          raise
            (Ill_typed
               (Session.show_term e ctx term
               ^ " does not have the type "
               ^ Session.show e ctx expected))
      | Core.Meta _, _ -> ()
      | Core.Def id, _ when id = Core.erased -> ()
      | _ -> agree (core_infer e ctx term))

let core_sort e ctx term =
  try infer_sort e ctx term
  with Unsolved_metavariable -> raise (Ill_typed "an unsolved metavariable")

let sort_is_known e ctx term =
  match infer_sort e ctx term with
  | _ -> true
  | exception Unsolved_metavariable -> false

let verify e ctx term expected =
  let depth = Core.depth e.Session.core in
  try
    core_check e ctx term expected;
    true
  with Ill_typed _ | Core.Internal _ | Unsolved_metavariable ->
    Core.restore_depth e.core depth;
    false
