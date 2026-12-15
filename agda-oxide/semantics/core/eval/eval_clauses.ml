module Application = Eval_application
module Deferred = Eval_deferred
module Faces = Eval_faces
module Fields = Eval_fields
module Identity = Eval_identity
module Interval = Eval_interval
module Limits = Eval_limits
module Literals = Eval_literals
module Naturals = Eval_naturals
module NaturalDemand = Eval_natural_demand
module Operands = Eval_operands
module Rewriting = Eval_rewriting

let rec case_body (engine : Operands.engine) st body env arguments =
  Term.tick st;
  match (body, arguments) with
  | ( Term.App
        ( Term.App (Term.App (Term.Def observer, Term.Var 1), Term.Var 0),
          Term.App (Term.App (Term.Def producer, Term.Var 1), Term.Var 0) ),
      [] )
    when st.Term.operand_capture = None
         && st.call_inference = Term.Unique
         && not (Operands.rewriting_active st) -> (
      match
        Naturals.observe_binary_call engine st observer producer
          (Operands.read_cell st env 1)
          (Operands.read_cell st env 0)
      with
      | This v -> v
      | Null -> engine.eval st env body)
  | Term.App (prefix, _), record :: rest
    when st.operand_capture = None && not (Operands.rewriting_active st) -> (
      match Fields.pending_field st 1 prefix with
      | Term.Field_call plan ->
          (* The partial call and its immediate resumption enter at the same
             depth. Only the resumed body ticks. Release its depth before
             applying any arguments of the projected function. *)
          field_parameters engine st env body;
          let value =
            Interval.project_field_call engine st record plan.field
              plan.projection
          in
          engine.apply_all st value rest
      | _ -> engine.apply_all st (engine.eval st env body) arguments)
  | Term.App _, [] when NaturalDemand.candidate st env -> (
      match NaturalDemand.reduce engine st env body with
      | This result -> result
      | Null -> engine.eval st env body)
  | _ -> engine.apply_all st (engine.eval st env body) arguments

(* Preserve the right-to-left order, failures and cost of the parameter
   terms. The verified field body reads only the missing record. *)
and field_parameters (engine : Operands.engine) st env = function
  | Term.App (fn, arg) ->
      ignore (engine.eval st env arg);
      field_parameters engine st env fn
  | _ -> ()

and run (engine : Operands.engine) st id tree env size arguments all =
  let module Tag = Operands.Constructor_tag in
  match tree with
  | Term.Body body -> leaf_body engine st id body env arguments
  | Term.Bind rest -> (
      match arguments with
      | argument :: remaining ->
          let #(tree, env, size, surplus) =
            Operands.bind_call rest
              ({ Term.operand_raw = argument } :: env)
              (size + 1) remaining
          in
          run engine st id tree env size surplus all
      | [] ->
          Rewriting.stuck_run engine st id all
            (Term.VDef (id, Term.spine_of all)))
  | Term.Bound (term, rest) ->
      run engine st id rest
        ({ Term.operand_raw = engine.eval st env term } :: env)
        (size + 1) arguments all
  | Term.Unreachable | Term.Copattern _ ->
      Rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, Term.rigid))
  | Term.Split_literal { slot; cases; fallback } ->
      run_literal engine st id slot cases fallback env size arguments all
  | Term.Split { slot; data; branches; _ } -> (
      let input = Operands.read_cell st env (size - 1 - slot) in
      let scrutinee = engine.force st input in
      (* The stuck call keeps its original arguments. Remember one input
         that forced through a solution to another flexible head, before
         any special handling of higher inductive constructors. *)
      (match (input, scrutinee) with
      | Term.VFlex _, Term.VFlex _
        when input != scrutinee && Limits.can_reuse_opening st ->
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
               match Operands.force_operand st path with
               | Term.VDef (head, spine) ->
                   head >= 0 && head = st.faces.transport
                   && size = slot + 1
                   && (not (Term.global st data).Term.sealed)
                   && st.operand_capture = None
                   && (not (Operands.rewriting_active st))
                   && Faces.has_path_branch st
                        (Term.datatype_info st data).Term.constructors branches
                        0
                   && Interval.path_transport engine st head spine
               | _ -> false ->
            let point = Operands.force_operand st point in
            let path = Operands.force_operand st path in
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
              | Term.Var 0 | Term.Var 1 -> Operands.force_operand st value
              | Term.Con _ | Term.Def _ | Term.Lit _ | Term.Meta _ ->
                  engine.eval st [] body
              | Term.App (Term.App (Term.Def target, Term.Var 0), Term.Var 2)
                when target = id -> (
                  match all with
                  | Term.VLit (Term.Nat m) :: Term.VLit (Term.Nat n) :: _
                    when m > 0 && n > 0 && Naturals.diagonal_leaf st id body ->
                      let pairs = min m n in
                      engine.apply_global st id
                        [
                          Term.VLit (Term.Nat (m - pairs));
                          Term.VLit (Term.Nat (n - pairs));
                        ]
                  | _ ->
                      leaf_eval engine st id
                        (value :: Operands.push_fields fields env)
                        body)
              | _ ->
                  leaf_eval engine st id
                    (value :: Operands.push_fields fields env)
                    body
            in
            engine.apply_all st result arguments
        | Some (count, subtree) ->
            run engine st id subtree
              (Operands.push_fields fields env)
              (size + count) arguments all
        | None ->
            Rewriting.stuck_run engine st id all
              (Term.VBlocked (id, Term.spine_of all, Term.rigid))
      in
      (* A polymorphic hcomp can retain a solved implicit argument in
         its spine. Observe only that carrier before selecting the
         datatype's composition clause. Keep the original stuck call. *)
      let matching_carrier comp = function
        | Term.VDef (head, _) -> head = data
        | Term.VFlex (meta, _) as carrier
          when comp >= 0 && comp = st.faces.hcomp && st.operand_capture = None
               && (not (Operands.rewriting_active st))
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
          Rewriting.stuck_run engine st id all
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
            Identity.split_index_transport engine st id data slot env arguments
          with
          | This result -> result
          | Null ->
              Rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | (Term.VBlocked _ | Term.VDef _) as v
        when st.faces.transport >= 0 && id >= 0 && slot < 64
             && size = slot + 1
             && arguments = [] && st.operand_capture = None
             && (not (Operands.rewriting_active st))
             && Tag.candidate st data v -> (
          match Identity.observed_tag engine st id data slot v with
          | This result -> result
          | Null ->
              Rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VBlocked (_, _, blocker) ->
          Rewriting.stuck_run engine st id all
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
        when let carrier = Operands.force_operand st carrier in
             size = slot + 1 && matching_carrier comp carrier -> (
          let base = Operands.force_operand st base in
          let sides = Operands.force_operand st sides in
          let face = Operands.force_operand st face in
          match
            Faces.split_composition engine st id data comp face sides base
              arguments slot env None
          with
          | This value -> value
          | Null ->
              Rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VDef _ -> (
          match Application.path_constructor engine st scrutinee with
          | Some (constructor, fields, _)
            when (Term.constructor_info st constructor).Term.datatype = data ->
              branch (Term.constructor_info st constructor).Term.ordinal fields
          | _ ->
              Rewriting.stuck_run engine st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VRigid _ ->
          Rewriting.stuck_run engine st id all
            (Term.VBlocked (id, Term.spine_of all, Term.rigid))
      | _ -> raise (Term.Internal "split on a non-data value"))

(* A leaf of a function with demand sites looks for demand heads while it
   runs, including in the calls it makes. *)
and[@inline] leaf_body (engine : Operands.engine) st id body env arguments =
  if Deferred.demand_leaf st id then (
    st.Term.demand_depth <- st.demand_depth + 1;
    match case_body engine st body env arguments with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else case_body engine st body env arguments

and leaf_eval (engine : Operands.engine) st id env body =
  if Deferred.demand_leaf st id then (
    st.Term.demand_depth <- st.demand_depth + 1;
    match engine.eval st env body with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else engine.eval st env body

and[@inline never] run_literal (engine : Operands.engine) st id slot cases
    fallback env size arguments all =
  match engine.force st (Operands.read_cell st env (size - 1 - slot)) with
  | Term.VLit literal ->
      let branch =
        Literals.literal_branch st cases fallback literal 0
          (Iarray.length cases)
      in
      run engine st id branch env size arguments all
  | Term.VFlex (meta, _) ->
      Rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, meta))
  | Term.VBlocked (_, _, blocker) ->
      Rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, blocker))
  | Term.VRigid _ | Term.VDef _ ->
      Rewriting.stuck_run engine st id all
        (Term.VBlocked (id, Term.spine_of all, Term.rigid))
  | _ -> raise (Term.Internal "split on a non-literal value")
