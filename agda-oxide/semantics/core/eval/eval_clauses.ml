module Constructor_tag = Eval_operands.Constructor_tag

let rec case_body (engine : Eval_operands.engine) st body env arguments =
  Term.tick st;
  match (body, arguments) with
  | ( Term.App
        ( Term.App (Term.App (Term.Def observer, Term.Var 1), Term.Var 0),
          Term.App (Term.App (Term.Def producer, Term.Var 1), Term.Var 0) ),
      [] )
    when st.Term.operand_capture = None
         && st.call_inference = Term.Unique
         && not (Eval_operands.rewriting_active st) -> (
      match
        Eval_naturals.observe_binary_call engine st observer producer
          (Eval_operands.read_cell st env 1)
          (Eval_operands.read_cell st env 0)
      with
      | This v -> v
      | Null -> engine.eval st env body)
  | Term.App (prefix, _), record :: rest
    when st.operand_capture = None && not (Eval_operands.rewriting_active st)
    -> (
      match Eval_fields.pending_field st 1 prefix with
      | Term.Field_call plan ->
          (* The partial call and its immediate resumption enter at the same
             depth. Only the resumed body ticks. Release its depth before
             applying any arguments of the projected function. *)
          field_parameters engine st env body;
          let value =
            Eval_interval.project_field_call engine st record plan.field
              plan.projection
          in
          engine.apply_all st value rest
      | _ -> engine.apply_all st (engine.eval st env body) arguments)
  | _ -> engine.apply_all st (engine.eval st env body) arguments

(* Preserve the right-to-left order, failures and cost of the parameter
   terms. The verified field body reads only the missing record. *)
and field_parameters (engine : Eval_operands.engine) st env = function
  | Term.App (fn, arg) ->
      ignore (engine.eval st env arg);
      field_parameters engine st env fn
  | _ -> ()

and run (engine : Eval_operands.engine) st id tree env size arguments all =
  match tree with
  | Term.Body body -> leaf_body engine st id body env arguments
  | Term.Bind rest -> (
      match arguments with
      | argument :: remaining ->
          let #(tree, env, size, surplus) =
            Eval_operands.bind_call rest
              ({ Term.operand_raw = argument } :: env)
              (size + 1) remaining
          in
          run engine st id tree env size surplus all
      | [] ->
          Eval_rewriting.stuck_run engine st id all
            (Term.VDef (id, Term.spine_of all)))
  | Term.Bound (term, rest) ->
      run engine st id rest
        ({ Term.operand_raw = engine.eval st env term } :: env)
        (size + 1) arguments all
  | Term.Unreachable | Term.Copattern _ ->
      Eval_rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, Term.rigid))
  | Term.Split_literal { slot; cases; fallback } ->
      run_literal engine st id slot cases fallback env size arguments all
  | Term.Split { slot; data; branches; _ } -> (
      let input = Eval_operands.read_cell st env (size - 1 - slot) in
      let scrutinee = engine.force st input in
      (* The stuck call keeps its original arguments. Remember one input
         that forced through a solution to another flexible head, before
         any special handling of higher inductive constructors. *)
      (match (input, scrutinee) with
      | Term.VFlex _, Term.VFlex _
        when input != scrutinee && Eval_limits.can_reuse_opening st ->
          st.scope.flexible_scrutinee <- This input
      | _ -> ());
      (* A higher inductive split observes the point of a transported
         path. Open it here so a resulting composition reaches the same
         branches as an explicit one. Keep ordinary path application lazy. *)
      let scrutinee =
        match scrutinee with
        | Term.VDef (elim, [ Term.EApp point; Term.EApp path; _; _; _; _ ])
          when elim >= 0
               && elim = st.Term.faces.path_elim
               &&
               match Eval_operands.force_operand st path with
               | Term.VDef (head, spine) ->
                   head >= 0 && head = st.faces.transport
                   && size = slot + 1
                   && (not (Term.global st data).Term.sealed)
                   && st.operand_capture = None
                   && (not (Eval_operands.rewriting_active st))
                   && Eval_faces.has_path_branch st
                        (Term.datatype_info st data).Term.constructors branches
                        0
                   && Eval_interval.path_transport engine st head spine
               | _ -> false ->
            let point = Eval_operands.force_operand st point in
            let path = Eval_operands.force_operand st path in
            Term.enter st;
            let result = engine.force st (engine.apply st path point) in
            st.depth <- st.depth - 1;
            result
        | _ -> scrutinee
      in
      let branch ordinal fields =
        match Iarray.get branches ordinal with
        | Some (_, Term.Bound (Term.Var 0, Term.Body body)) ->
            (* Bind the newest value before charging the body. A nullary
               branch takes it from the environment surrounding the split. *)
            let value =
              match fields with field :: _ -> field | [] -> Term.lookup env 0
            in
            Term.tick st;
            let result =
              match body with
              | Term.Var 0 | Term.Var 1 -> Eval_operands.force_operand st value
              | Term.Con _ | Term.Def _ | Term.Lit _ | Term.Meta _ ->
                  engine.eval st [] body
              | Term.App (Term.App (Term.Def target, Term.Var 0), Term.Var 2)
                when target = id -> (
                  match all with
                  | Term.VLit (Term.Nat m) :: Term.VLit (Term.Nat n) :: _
                    when m > 0 && n > 0
                         && Eval_naturals.diagonal_leaf st id body ->
                      let pairs = min m n in
                      engine.apply_global st id
                        [
                          Term.VLit (Term.Nat (m - pairs));
                          Term.VLit (Term.Nat (n - pairs));
                        ]
                  | _ ->
                      leaf_eval engine st id
                        (value :: Eval_operands.push_fields fields env)
                        body)
              | _ ->
                  leaf_eval engine st id
                    (value :: Eval_operands.push_fields fields env)
                    body
            in
            engine.apply_all st result arguments
        | Some (count, subtree) ->
            run engine st id subtree
              (Eval_operands.push_fields fields env)
              (size + count) arguments all
        | None ->
            Eval_rewriting.stuck_run engine st id all
              (Term.VBlocked (id, Term.spine_of all, Term.rigid))
      in
      (* A polymorphic hcomp can retain a solved implicit argument in
         its spine. Observe only that carrier before selecting the
         datatype's composition clause. Keep the original stuck call. *)
      let matching_carrier comp = function
        | Term.VDef (head, _) -> head = data
        | Term.VFlex (meta, _) as carrier
          when comp >= 0 && comp = st.faces.hcomp && st.operand_capture = None
               && (not (Eval_operands.rewriting_active st))
               && Term.meta_solved st meta -> (
            Term.tick st;
            match engine.force st carrier with
            | Term.VDef (head, _) -> head = data
            | _ -> false)
        | _ -> false
      in
      match scrutinee with
      | Term.VCon (constructor, fields) ->
          branch (Term.constructor_info st constructor).Term.ordinal fields
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
        when st.nat_zero >= 0 ->
          if Term.natural_zero number then
            branch (Term.constructor_info st st.nat_zero).Term.ordinal []
          else
            branch (Term.constructor_info st st.nat_suc).Term.ordinal
              [ { Term.operand_raw = Term.VLit (Term.natural_pred number) } ]
      | _ when Term.eta_record st data ->
          let info = Term.datatype_info st data in
          let fields = ref [] in
          Array.iteri
            (fun field projection ->
              fields :=
                {
                  Term.operand_raw =
                    (if Term.irrelevant_field info field then
                       Term.VDef (Term.erased, [])
                     else engine.project st scrutinee field projection);
                }
                :: !fields)
            info.Term.projections;
          branch 0 !fields
      | Term.VFlex (meta, _) ->
          Eval_rewriting.stuck_run engine st id all
            (Term.VBlocked (id, Term.spine_of all, meta))
      | (Term.VDef (head, _) | Term.VBlocked (head, _, _))
        when st.faces.transport >= 0
             && size = slot + 1
             && slot >= 3
             && (head = st.faces.transport
                ||
                match scrutinee with
                | Term.VBlocked (_, _, k) -> k = Term.rigid
                | _ -> false)
             && (Term.datatype_info st data).Term.indices = 1 -> (
          match
            Eval_identity.split_index_transport engine st id data slot env
              arguments
          with
          | This result -> result
          | Null ->
              Eval_rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | (Term.VBlocked _ | Term.VDef _) as v
        when st.faces.transport >= 0 && id >= 0 && slot < 64
             && size = slot + 1
             && arguments = [] && st.operand_capture = None
             && (not (Eval_operands.rewriting_active st))
             && Constructor_tag.candidate st data v -> (
          match Eval_identity.observed_tag engine st id data slot v with
          | This result -> result
          | Null ->
              Eval_rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VBlocked (_, _, blocker) ->
          Eval_rewriting.stuck_run engine st id all
            (Term.VBlocked (id, Term.spine_of all, blocker))
      | Term.VDef
          ( comp,
            [
              Term.EApp base;
              Term.EApp sides;
              Term.EApp face;
              Term.EApp carrier;
              _;
            ] )
        when let carrier = Eval_operands.force_operand st carrier in
             size = slot + 1 && matching_carrier comp carrier -> (
          let base = Eval_operands.force_operand st base in
          let sides = Eval_operands.force_operand st sides in
          let face = Eval_operands.force_operand st face in
          match
            Eval_faces.split_composition engine st id data comp face sides base
              arguments slot env None
          with
          | This value -> value
          | Null ->
              Eval_rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VDef _ -> (
          match Eval_application.path_constructor engine st scrutinee with
          | Some (constructor, fields, _)
            when (Term.constructor_info st constructor).Term.datatype = data ->
              branch (Term.constructor_info st constructor).Term.ordinal fields
          | _ ->
              Eval_rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VRigid _ ->
          Eval_rewriting.stuck_run engine st id all
            (Term.VBlocked (id, Term.spine_of all, Term.rigid))
      | _ -> raise (Term.Internal "split on a non-data value"))

(* A leaf of a function with demand sites looks for demand heads while it
   runs, including in the calls it makes. *)
and[@inline] leaf_body (engine : Eval_operands.engine) st id body env arguments
    =
  if Eval_deferred.demand_leaf st id then (
    st.Term.demand_depth <- st.demand_depth + 1;
    match case_body engine st body env arguments with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else case_body engine st body env arguments

and leaf_eval (engine : Eval_operands.engine) st id env body =
  if Eval_deferred.demand_leaf st id then (
    st.Term.demand_depth <- st.demand_depth + 1;
    match engine.eval st env body with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else engine.eval st env body

and[@inline never] run_literal (engine : Eval_operands.engine) st id slot cases
    fallback env size arguments all =
  match engine.force st (Eval_operands.read_cell st env (size - 1 - slot)) with
  | Term.VLit literal ->
      let branch =
        Eval_literals.literal_branch st cases fallback literal 0
          (Iarray.length cases)
      in
      run engine st id branch env size arguments all
  | Term.VFlex (meta, _) ->
      Eval_rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, meta))
  | Term.VBlocked (_, _, blocker) ->
      Eval_rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, blocker))
  | Term.VRigid _ | Term.VDef _ ->
      Eval_rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, Term.rigid))
  | _ -> raise (Term.Internal "split on a non-literal value")
