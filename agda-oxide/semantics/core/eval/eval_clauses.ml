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
module SplitCompositions = Eval_split_compositions

(* A higher inductive split can occur in the first field of a tagged
   pair. The generated composition clause transports the remaining
   telescope backwards. Keep the second field fixed only when this
   transport computes to the identity. *)
let split_tagged_pair (engine : Operands.engine) st fn data slot all comp face
    sides base =
  let module Build = Operands.Build in
  let ( <@> ) = Operands.( <@> ) in
  let exception Unsupported in
  let require condition = if not condition then raise Unsupported in
  let entry id =
    require (id >= 0);
    let global = Term.global st id in
    require (not global.Term.sealed);
    global
  in
  let datatype id =
    match (entry id).definition with
    | Term.Datatype info when info.defined && info.indices = 0 -> info
    | _ -> raise Unsupported
  in
  let rec apply ty args =
    Term.tick st;
    match (args, engine.force st ty) with
    | [], ty -> ty
    | x :: xs, Term.VPi (_, _, body) -> apply (engine.instantiate st body x) xs
    | _ -> raise Unsupported
  in
  let parameters (info : Term.datatype) spine =
    require
      (info.Term.parameters <= 32
      && List.compare_length_with spine info.parameters = 0
      && List.for_all (function Term.EApp _ -> true | _ -> false) spine);
    Operands.arguments_of st spine
  in
  let rec binds n tree =
    Term.tick st;
    match (n, tree) with
    | 0, _ -> tree
    | n, Term.Bind next -> binds (n - 1) next
    | _ -> raise Unsupported
  in
  let branches owner at = function
    | Term.Split { slot; data; branches; index_refinements = None }
      when owner = data && at = slot ->
        branches
    | _ -> raise Unsupported
  in
  let branch owner at constructor count tree =
    let info =
      match (entry constructor).definition with
      | Term.Constructor info when info.datatype = owner && info.fields = count
        ->
          info
      | _ -> raise Unsupported
    in
    match Iarray.get (branches owner at tree) info.ordinal with
    | Some (arity, body) when arity = count -> body
    | _ -> raise Unsupported
  in
  try
    let root = entry fn in
    let tree =
      match root.definition with
      | Term.Function { tree = Some tree; _ } -> tree
      | _ -> raise Unsupported
    in
    let prefix, packed, tag, pair, second =
      match List.rev all with
      | (Term.VCon (tag, [ { operand_raw = Term.VCon (pair, [ second; _ ]) } ])
         as packed)
        :: rev ->
          (List.rev rev, packed, tag, pair, Operands.force_operand st second)
      | _ -> raise Unsupported
    in
    let outer = slot - 3 in
    (* Read the parameterized type of the argument from the function
       telescope, then the pair type from its constructor. *)
    let wrapper, params, result =
      match apply root.type_value prefix with
      | Term.VPi (_, Term.VDef (wrapper, args), body)
        when not (Term.free_in 0 body.body) ->
          ( wrapper,
            parameters (datatype wrapper) args,
            engine.force st (engine.instantiate st body packed) )
      | _ -> raise Unsupported
    in
    let pair_type, pair_args =
      match apply (entry tag).type_value params with
      | Term.VPi (_, Term.VDef (id, args), _) ->
          (id, parameters (datatype id) args)
      | _ -> raise Unsupported
    in
    let info = datatype pair_type in
    require (info.record && info.eta && info.irrelevant = [| false; false |]);
    let family =
      match info.transport_parameters with
      | [| Term.Type_parameter _; Term.Family_parameter { position; _ } |]
        when position >= 0 && position < info.parameters ->
          List.nth pair_args position
      | _ -> raise Unsupported
    in
    (match engine.force st family with
    | Term.VLam (_, body) when not (Term.free_in 0 body.body) -> (
        match engine.force st (engine.instantiate st body base) with
        | Term.VDef (id, []) ->
            let ty = datatype id in
            require ((not ty.record) && ty.parameters = 0)
        | _ -> raise Unsupported)
    | _ -> raise Unsupported);
    (* The tag introduces its field and a copy of that field. Splitting
       the field introduces two components followed by their copies.
       Only accept these variable aliases, with no further refinement. *)
    let tree =
      match branch wrapper outer tag 1 (binds (outer + 1) tree) with
      | Term.Bound (Term.Var 0, t) -> t
      | _ -> raise Unsupported
    in
    let tree =
      match branch pair_type (outer + 1) pair 2 tree with
      | Term.Bound (Term.Var 1, Term.Bound (Term.Var 1, t)) -> t
      | _ -> raise Unsupported
    in
    let input = datatype data in
    require
      ((not input.record)
      && SplitCompositions.has_path_branch st input.constructors
           (branches data slot tree) 0);
    let level =
      match result with
      | Term.VDef (target, args) -> (
          let info = datatype target in
          require (not info.record);
          match apply (entry target).type_value (parameters info args) with
          | Term.VSort (Term.VUniverse level) -> level
          | _ -> raise Unsupported)
      | _ -> raise Unsupported
    in
    let transport = st.Term.faces.transport in
    let names =
      match ((entry comp).definition, (entry transport).definition) with
      | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
          Term.Primitive (Term.Kan (Term.Transport, other)) )
        when names = other ->
          names
      | _ -> raise Unsupported
    in
    (* The result can have parameters. Even a constant line can require
       transport on its walls, so keep the full heterogeneous composition. *)
    let builder = Build.create () in
    let cap = Build.capture builder in
    let prefix = Build.applied (Build.global fn) (List.map cap prefix) in
    let field = cap second and walls = cap sides in
    let con id _ = Term.Con id in
    let image x = prefix <@> (con tag <@> (con pair <@> x <@> field)) in
    let system =
      Build.lambda "i" (fun i ->
          Build.lambda ~irrelevant:true "o" (fun o -> image (walls <@> i <@> o)))
    in
    let start = image (cap base) in
    let env = Build.environment builder in
    let run term = engine.eval st env (term 0) in
    let constant v =
      Term.VLam
        ( Term.explicit "i",
          { Term.env = [ { operand_raw = v } ]; body = Term.Var 1 } )
    in
    Term.enter st;
    let value =
      Faces.heterogeneous_composition engine st ~transport ~composition:comp
        names (constant level) (constant result) face (run system) (run start)
        []
    in
    st.depth <- st.depth - 1;
    This value
  with Unsupported -> Null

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
      (* At a higher inductive split, observe the point of a transported
         or composed path. Keep ordinary path applications lazy. *)
      let path_value operand =
        match Operands.force_operand st operand with
        | Term.VCall _ as path -> engine.force st path
        | path -> path
      in
      let composed head = function
        | [
            Term.EApp _;
            Term.EApp _;
            Term.EApp _;
            Term.EApp carrier;
            Term.EApp _;
          ]
          when head = st.faces.hcomp && st.faces.union >= 0 -> (
            match engine.force st (Operands.force_operand st carrier) with
            | Term.VDef (p, [ _; _; _; _ ]) -> p = st.faces.path
            | _ -> false)
        | _ -> false
      in
      let scrutinee =
        match scrutinee with
        | Term.VDef (elim, [ Term.EApp point; Term.EApp path; _; _; _; _ ])
          when elim >= 0
               && elim = st.Term.faces.path_elim
               &&
               match path_value path with
               | Term.VDef (head, spine) ->
                   head >= 0
                   && (head = st.faces.transport || head = st.faces.hcomp)
                   && size = slot + 1
                   && (not (Term.global st data).Term.sealed)
                   && st.operand_capture = None
                   && (not (Operands.rewriting_active st))
                   && SplitCompositions.has_path_branch st
                        (Term.datatype_info st data).Term.constructors branches
                        0
                   && (Interval.path_transport engine st head spine
                      || composed head spine)
               | _ -> false ->
            let point = Operands.force_operand st point in
            let path = path_value path in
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
      (* A polymorphic hcomp can retain a solved implicit argument or
         the computed image of a type family. Inspect only the carrier
         before selecting the datatype's composition clause. Keep the
         original stuck call. *)
      let matching_carrier comp = function
        | Term.VDef (head, _) -> head = data
        | Term.VCall (_, _, Term.VDef (head, _))
          when comp >= 0 && comp = st.faces.hcomp && st.operand_capture = None
               && not (Operands.rewriting_active st) ->
            head = data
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
             (size = slot + 1
             || size = slot + 4
                && slot >= 3 && slot <= 35 && arguments = [] && comp >= 0
                && comp = st.faces.hcomp && st.operand_capture = None
                && st.call_inference = Term.Unique
                && (not (Operands.rewriting_active st))
                && List.compare_length_with all (slot - 2) = 0)
             && matching_carrier comp carrier -> (
          let base = Operands.force_operand st base in
          let sides = Operands.force_operand st sides in
          let face = Operands.force_operand st face in
          match
            if size = slot + 4 then
              split_tagged_pair engine st id data slot all comp face sides base
            else
              SplitCompositions.split_composition engine st id data comp face
                sides base arguments slot env None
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
    match Deferred.recursive_step engine st env id body with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else Deferred.recursive_step engine st env id body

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
