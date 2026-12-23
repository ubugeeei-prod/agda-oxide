module Calls = Eval_limits.Calls
module Limits = Eval_limits
module Interval = Eval_interval
module Levels = Eval_levels
module Naturals = Eval_naturals
module Operands = Eval_operands
module Paths = Eval_paths
module ReductionRules = Eval_reduction_rules
module Rewriting = Eval_rewriting
module TransportedFields = Eval_transported_fields

(* The number of arguments when a spine applies exactly the variables
   [0 .. n - 1] in order, as a metavariable sees its own context. Any
   other spine gives -1. The newest argument comes first. *)
let[@zero_alloc] identity_arity spine =
  let rec length count = function
    | [] -> count
    | _ :: rest -> length (count + 1) rest
  in
  let rec check expected = function
    | [] -> expected = 0
    | Term.EApp { Term.operand_raw = Term.VRigid (level, []) } :: rest ->
        level = expected - 1 && check level rest
    | _ -> false
  in
  let arity = length 0 spine in
  if check arity spine then arity else -1

(* Unique and lossy inference produce the same instance on every use.
   Captured syntax, rewriting and line reading observe evaluation. *)
let[@inline] reusable_instance st =
  st.Term.operand_capture = None
  && (not (Operands.rewriting_active st))
  && (not st.scope.reading_line)
  && match st.call_inference with Term.Marked _ -> false | _ -> true

(* Every consumed operand is an in-scope variable. [supplied] starts with
   the rightmost argument, and [tail] starts at the next unconsumed slot. *)
let rec eval_variable_call (engine : Operands.engine) st env supplied tail index
    head =
  let #(head, tail, next) = Operands.variable_run head tail (index + 2) in
  let count = next - index in
  let result =
    match head with
    | Term.Meta id -> eval_meta_slice engine st id supplied tail count
    | Term.Def id -> (
        (* A saturated field call needs only the record at the head of [supplied]. *)
        let global = st.Term.globals.(id) in
        match global.Term.call_plan with
        | Term.Field_call plan when plan.remaining_binders = count - 1 -> (
            match global.definition with
            | Term.Function
                { Term.tree = Some (Term.Bind tree); Term.builtin = None; _ }
              when tree == plan.after_first ->
                Term.enter st;
                Term.tick st;
                let value =
                  engine.project st
                    (Operands.force_operand st (List.hd supplied))
                    plan.field plan.projection
                in

                st.depth <- st.depth - 1;
                This value
            | _ -> Null)
        | _ -> Null)
    | _ -> Null
  in
  match result with
  | This value -> value
  | Null ->
      let #(first, rest) = Operands.collect_slice st supplied tail [] in
      engine.eval_application_from st env tail next head first rest

and eval_meta_slice (engine : Operands.engine) st id supplied tail count =
  match st.Term.metas.(id).Term.solution with
  | None -> This (Term.VFlex (id, Operands.slice_spine supplied tail))
  | Some (Term.VLam (_, closure)) -> (
      match Operands.applied_leaf closure.Term.body (count - 1) with
      | Null -> Null
      | This body ->
          Term.enter st;
          let value =
            match body with
            | Term.Var slot ->
                Operands.slice_variable st supplied count closure.env slot
            | Term.Proj (Term.Var slot, field, projection) ->
                engine.project st
                  (Operands.slice_variable st supplied count closure.env slot)
                  field projection
            (* These operands read a single slot and never capture its binding cell. *)
            | Term.App ((Term.Def _ as head), Term.Var slot) ->
                eval_application engine st [] head
                  (Operands.slice_variable st supplied count closure.env slot)
                  []
            | Term.Sort (Term.Universe (Term.Var slot)) ->
                Term.VSort
                  (Term.VUniverse
                     (Operands.slice_variable st supplied count closure.env slot))
            | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _ ->
                engine.eval st [] body
            | _ ->
                engine.eval st
                  (Operands.bind_slice supplied tail closure.env)
                  body
          in
          st.depth <- st.depth - 1;
          This value)
  | Some _ -> Null

(* Hold the first argument separately. Neutral globals can build their
   retained spine directly, without boxing that argument in a temporary list. *)
and eval_application (engine : Operands.engine) st env head first rest =
  let ordinary () = engine.eval_application_from st env env 0 head first rest in
  match head with
  | Term.App (prefix, path) when st.Term.faces.path >= 0 -> (
      match Term.spine4 prefix with
      | Term.Applied4 (Term.Def id, level, family, left, right)
        when st.operand_capture = None
             && (not (Operands.rewriting_active st))
             && (not st.globals.(id).Term.sealed)
             && st.globals.(id).Term.definition = Term.Primitive Term.Path_apply
        ->
          eval_path engine st env id level family left right path first rest
      | _ -> ordinary ())
  | _ -> ordinary ()

(* The point is evaluated first. Once it selects an endpoint the other
   inputs are unnecessary. In the interior try the path before building
   its type and endpoints. Only a retained path call needs them after
   its body applies, to keep the eliminator for a later endpoint. Keep
   the original arguments except when forcing the path exposes a
   constructor needed by a later split. *)
and eval_path (engine : Operands.engine) st env id level family left right path
    first rest =
  Term.tick st;
  let point = force engine st first in
  match Interval.interval_endpoint st point with
  | Some Term.Interval_zero ->
      apply_all engine st (engine.eval st env left) rest
  | Some _ -> apply_all engine st (engine.eval st env right) rest
  | None -> (
      let original = engine.eval st env path in
      let path = force engine st original in
      match Interval.path_body engine st path point with
      | This value -> (
          match original with
          | Term.VCall _ when Interval.retains_path st ->
              let right = engine.eval st env right in
              let left = engine.eval st env left in
              let family = engine.eval st env family in
              let level = engine.eval st env level in
              apply_all engine st
                (Operands.remember_call st id
                   (Term.spine_of
                      [ level; family; left; right; original; point ])
                   value)
                rest
          | _ -> apply_all engine st value rest)
      | Null ->
          stuck_path engine st env id level family left right original first
            point path rest)

(* Resume after the interior path was evaluated and forced. Only a stuck
   eliminator needs the level, family and endpoints. Keep the original
   argument for readback unless forcing exposed a constructor. *)
and stuck_path (engine : Operands.engine) st env id level family left right
    original first point path rest =
  let right = engine.eval st env right in
  let left = engine.eval st env left in
  let family = engine.eval st env family in
  let level = engine.eval st env level in
  let stored = match path with Term.VCon _ -> path | _ -> original in
  Interval.interval_stuck id
    (level :: family :: left :: right :: stored :: first :: rest)
    [ point; path ]

and instantiate (engine : Operands.engine) st closure argument =
  instantiate_body engine st closure.Term.env closure.body argument

and instantiate_body (engine : Operands.engine) st env body argument =
  apply_body engine st env body argument []

and apply_all (engine : Operands.engine) st fn = function
  | [] -> fn
  | argument :: rest -> apply_from engine st fn argument rest

and apply_from (engine : Operands.engine) st fn argument rest =
  match fn with
  | Term.VLam (_, { Term.env; Term.body }) ->
      apply_body engine st env body argument rest
  | _ -> apply_all engine st (apply engine st fn argument) rest

(* Consecutive lambdas share one depth slot until the final body returns.
   A variable body selects an existing value. Other bodies need the environment
   extended with exactly the consumed prefix, including for partial application. *)
and apply_body (engine : Operands.engine) st env body argument rest =
  Term.enter st;
  let #(value, surplus) =
    match (body, rest) with
    | Term.Lam (_, inner), next :: more ->
        let #(leaf, last, tail, distance) =
          Operands.curried_leaf inner next more 1
        in
        (* [distance] is the index of the outermost supplied binder. The
           intervening arguments occur in reverse de Bruijn order in [rest]. *)
        let value =
          match leaf with
          | Term.Var 0 -> last
          | Term.Var i when i = distance -> argument
          | Term.Var i when i > distance ->
              Operands.read_cell st env (i - distance - 1)
          | Term.Var i when i > 0 -> Term.lookup rest (distance - i - 1)
          | leaf ->
              engine.eval st
                (Operands.bind_prefix
                   ({ Term.operand_raw = argument } :: env)
                   rest tail)
                leaf
        in
        #(value, tail)
    | _ ->
        let value =
          match body with
          | Term.Var 0 -> argument
          | Term.Var index -> Operands.read_cell st env (index - 1)
          | body -> engine.eval st ({ Term.operand_raw = argument } :: env) body
        in
        #(value, rest)
  in

  st.Term.depth <- st.depth - 1;
  apply_all engine st value surplus

(* The ordinary argument after an interval belongs to the branch.
   Its two faces are the endpoint functions at that same argument. *)
and path_constructor (engine : Operands.engine) st value =
  match Operands.observed st value with
  | Term.VDef
      ( head,
        [
          Term.EApp (arg as arg_operand);
          Term.EApp (i as i_operand);
          Term.EApp { Term.operand_raw = Term.VCon (id, fields) };
          Term.EApp y;
          Term.EApp x;
          _;
          _;
        ] )
    when st.Term.globals.(head).Term.definition = Term.Primitive Term.Path_apply
    ->
      let arg = Operands.force_operand st arg in
      let i = Operands.force_operand st i in
      let y = Operands.force_operand st y in
      let x = Operands.force_operand st x in
      Some
        ( id,
          arg_operand :: i_operand :: fields,
          Paths.Line_faces (i, apply engine st x arg, apply engine st y arg) )
  | value -> Paths.direct_path_constructor st value

and apply (engine : Operands.engine) st fn argument =
  engine.apply st fn argument

and apply_resuming resume (engine : Operands.engine) (st : Term.t) fn argument =
  match fn with
  | Term.VField_transport (id, spine) ->
      Term.VField_transport
        (id, Term.EApp { Term.operand_raw = argument } :: spine)
  | Term.VCall (_, _, result) when st.scope.reading_line ->
      apply_resuming resume engine st result argument
  | Term.VPending pending ->
      apply_resuming resume engine st (reduct engine st pending) argument
  | Term.VCall (id, spine, result) ->
      Operands.remember_call st id
        (Term.EApp { Term.operand_raw = argument } :: spine)
        (apply_resuming resume engine st result argument)
  | Term.VLam (_, closure) -> instantiate engine st closure argument
  | Term.VRigid (level, spine) ->
      Term.VRigid (level, Term.EApp { Term.operand_raw = argument } :: spine)
  | Term.VCon (constructor, fields) ->
      if constructor = st.Term.nat_suc then
        match force engine st argument with
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n) ->
            Term.VLit (Term.natural_add n (Term.Nat 1))
        | _ -> Term.VCon (constructor, [ { Term.operand_raw = argument } ])
      else Term.VCon (constructor, { Term.operand_raw = argument } :: fields)
  | Term.VDef (id, spine) -> (
      match st.globals.(id).Term.definition with
      | Term.Primitive Term.Path_apply
        when List.compare_length_with spine 6 >= 0 ->
          (* A neutral path at an interior point stays neutral under
             further eliminations, including a projected function. *)
          Term.VDef (id, Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.Primitive (Term.Kan _ | Term.Partial_union _ | Term.Sub_out _)
        when List.exists
               (function Term.EProj _ -> true | Term.EApp _ -> false)
               spine ->
          (* The argument belongs to a field of the neutral result. Replaying
             it as an argument to the primitive would lose the projection. *)
          Term.VDef (id, Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.Function _ when st.call_inference = Term.Lossy ->
          resume engine st id
            (Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.Function _ | Term.Primitive _ ->
          engine.apply_global st id
            (Operands.arguments_of st
               (Term.EApp { Term.operand_raw = argument } :: spine))
      | Term.Axiom
        when Operands.rewriting_active st
             && List.for_all
                  (function Term.EApp _ -> true | Term.EProj _ -> false)
                  spine ->
          engine.apply_global st id
            (Operands.arguments_of st
               (Term.EApp { Term.operand_raw = argument } :: spine))
      | _ -> Term.VDef (id, Term.EApp { Term.operand_raw = argument } :: spine))
  | Term.VFlex _ | Term.VBlocked _ -> (
      (* In [f x], the solution of [f] can be [run ?bundle].
         Keep that checked call for lossy comparison with [run b y].
         Forcing the projection first would discard the other fields. *)
      let head =
        match (fn, argument) with
        | Term.VFlex (meta, spine), Term.VFlex _
          when st.call_inference = Term.Lossy
               && st.faces.path < 0 && st.operand_capture = None
               && st.retain_calls
               && (not (Operands.rewriting_active st))
               && Term.meta_solved st meta
               && st.metas.(meta).instance = None -> (
            let solution = Option.get st.metas.(meta).solution in
            match solve_spine engine st fn meta solution spine with
            | Term.VCall
                ( id,
                  Term.EApp { operand_raw = Term.VFlex (receiver, _) } :: _,
                  Term.VFlex (field, Term.EProj (0, _) :: _) ) as call
              when receiver = field
                   && (not (Term.meta_solved st field))
                   && id >= 0
                   && id < st.scope.completed_globals ->
                call
            | value -> force engine st value)
        | _ -> force engine st fn
      in
      match head with
      | Term.VFlex (meta, spine) ->
          Term.VFlex (meta, Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.VBlocked (id, spine, blocker)
        when Term.is_undefined blocker
             && Term.undefined_function blocker = id
             && Operands.rewriting_active st
             && Term.rewrite_rules_for st id <> []
             && Rewriting.plain_spine st spine ->
          (* Even with the function body withheld, the next argument
             can saturate a public rewrite rule for its head. *)
          let spine = Term.EApp { Term.operand_raw = argument } :: spine in
          Rewriting.rewrite engine st id
            (Operands.arguments_of st spine)
            (Term.VBlocked (id, spine, blocker))
      | Term.VBlocked (id, spine, _)
        when Operands.rewriting_active st
             && Rewriting.awaiting_argument st id spine ->
          engine.apply_global st id
            (Operands.arguments_of st
               (Term.EApp { Term.operand_raw = argument } :: spine))
      | Term.VBlocked (id, spine, blocker) ->
          Term.VBlocked
            (id, Term.EApp { Term.operand_raw = argument } :: spine, blocker)
      | reduced -> apply_resuming resume engine st reduced argument)
  | Term.VPi _ | Term.VSort _ | Term.VLit _ | Term.VLevel _ ->
      raise (Term.Internal "applied a value that is not a function")

(* A TC continuation receives a checked operand along with its ordinary
   value. Key its syntax by the fresh environment cell, so equal values
   in different bindings never share syntax. *)
and apply_with_operand (engine : Operands.engine) st fn argument operand =
  match st.Term.operand_capture with
  | None -> apply engine st fn argument
  | Some capture -> (
      match force engine st fn with
      | Term.VLam (_, closure) ->
          let env = { Term.operand_raw = argument } :: closure.Term.env in

          Operands.remember_operand st capture (Term.Bound_operand env) operand;
          Term.enter st;
          let value = engine.eval st env closure.body in
          st.depth <- st.depth - 1;
          value
      | Term.VDef (id, spine) as fn
        when Operands.captures_continuation st capture id spine ->
          let computation = apply engine st fn argument in
          Operands.remember_operand st capture
            (Term.Application_operand computation) operand;
          computation
      | fn -> apply engine st fn argument)

and apply_elim (engine : Operands.engine) st value = function
  | Term.EApp argument ->
      let argument = Operands.force_operand st argument in
      apply engine st value argument
  | Term.EProj (field, projection) -> engine.project st value field projection

(* A solved spine can be opened for comparison and again for its
   type. The entry solution stamp also excludes speculative changes.
   Keep the exposed value, before forcing away a retained call. *)
and solve_spine (engine : Operands.engine) st original meta solution spine =
  if
    st.Term.call_inference = Term.Lossy
    && spine <> []
    && Limits.can_reuse_opening st
  then (
    let key = Calls.solution_key meta in
    let found =
      if Array.length st.scope.call_reads = 0 then Null
      else Calls.find st key [ original ]
    in
    match found with
    | This value -> value
    | Null ->
        let before = st.fuel in
        let value = apply_spine engine st solution spine in
        if before - st.fuel >= 4096 then Calls.save st key [ original ] value;
        value)
  else apply_spine engine st solution spine

(* A solution is a closed body. Agda instantiates it once, whereas
   evaluating that body again repeats every call it retains. Share the
   weak head at the metavariable's own context until a retraction.
   Retain only heads that cost at least 256 steps. Decision 2290. *)
and force_solution (engine : Operands.engine) st original meta cell solution
    spine =
  let arity = identity_arity spine in
  if arity < 0 || not (reusable_instance st) then
    force engine st (solve_spine engine st original meta solution spine)
  else
    let lossy = st.Term.call_inference = Term.Lossy in
    match cell.Term.instance with
    | Some found
      when found.Term.of_solution == solution
           && found.arity = arity && found.lossy = lossy
           && found.epoch = st.retractions ->
        Term.tick st;
        force engine st found.forced
    | _ ->
        let epoch = st.retractions and before = st.fuel in
        let forced =
          force engine st (solve_spine engine st original meta solution spine)
        in
        (match cell.solution with
        | Some current
          when current == solution && st.retractions = epoch
               && before - st.fuel >= 256 ->
            if Option.is_none cell.instance then
              st.instanced <- meta :: st.instanced;
            cell.instance <-
              Some { Term.of_solution = solution; arity; epoch; lossy; forced }
        | _ -> ());
        forced

and apply_spine (engine : Operands.engine) st value spine =
  match spine with
  | [] -> value
  | elim :: rest -> apply_elim engine st (apply_spine engine st value rest) elim

and reapply (engine : Operands.engine) st id spine =
  (* Run a stuck function again: leading applications, then the remainder. *)
  let rec split arguments = function
    | Term.EApp value :: rest ->
        let value = Operands.force_operand st value in
        split (value :: arguments) rest
    | rest -> (List.rev arguments, rest)
  in
  let arguments, rest = split [] (List.rev spine) in
  List.fold_left (apply_elim engine st)
    (engine.apply_global st id arguments)
    rest

(* Only an observation needs the transported function. Keep its checked
   projection through application and readback. Replay the suffix in
   source order and disable deferral of this particular projection. *)
and force_field_transport (engine : Operands.engine) st id spine =
  let rec replay rest = function
    | Term.EProj (field, projection)
      :: ([ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ] as
          prefix) ->
        let base = Operands.force_operand st base in
        let face = Operands.force_operand st face in
        let family = Operands.force_operand st family in
        Term.enter st;
        let fn =
          TransportedFields.project_transport engine st ~defer:false id prefix
            family face base field projection
        in
        let result = List.fold_left (apply_elim engine st) fn rest in
        st.Term.depth <- st.depth - 1;
        result
    | elim :: tail ->
        Term.tick st;
        replay (elim :: rest) tail
    | [] -> raise (Term.Internal "malformed transported field")
  in
  Term.tick st;
  replay [] spine

(* The reduct of a call whose unfolding was left pending. It is kept for
   later uses only outside trials, whose solutions can be undone, and while
   calls are retained: termination hides the trees it checks. *)
and reduct (engine : Operands.engine) st (pending : Term.pending) =
  match Atomic.get pending.reduct with
  | Some (generation, value) when generation = st.Term.scope.generation -> value
  | Some _ | None ->
      let value =
        st.Term.scope.undeferred <- pending.callee;
        match
          engine.apply_global st pending.callee
            (Operands.arguments_of st pending.arguments)
        with
        | Term.VCall (_, _, value) -> value
        | value -> value
      in
      if
        st.Term.solution_trail = None
        && st.operand_capture = None && st.retain_calls
        && not (Operands.rewriting_active st)
      then Atomic.set pending.reduct (Some (st.scope.generation, value));
      value

and force (engine : Operands.engine) st value =
  match value with
  | Term.VField_transport (id, spine) ->
      force engine st (force_field_transport engine st id spine)
  | Term.VCall (_, _, result) -> force engine st result
  | Term.VPending pending -> force engine st (reduct engine st pending)
  | Term.VDef (id, [ Term.EApp tail; Term.EApp count ])
    when Naturals.left_addition st id -> (
      match
        (Operands.force_operand st tail, Operands.force_operand st count)
      with
      | ( (Term.VRigid _ as tail),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as count) ) ->
          Term.tick st;
          if Term.natural_zero count then tail
          else
            Term.VCon
              ( st.Term.nat_suc,
                [
                  {
                    Term.operand_raw =
                      Naturals.offset id (Term.natural_pred count) tail;
                  };
                ] )
      | _ -> value)
  (* Agda's fast reducer handles zero and suc before constructor rewriting. *)
  | Term.VCon (id, fields)
    when st.rewriting.constructor_heads && id <> st.nat_suc && id <> st.nat_zero
    -> (
      match Term.rewrite_rules_for st id with
      | [] -> value
      (* Agda 2.8.0's matcher requires a complete substitution. The
         constructor's parameters are absent from its fields. *)
      | _ when (Term.constructor_info st id).Term.parameters <> 0 -> value
      | rules ->
          ReductionRules.try_rewrite engine st
            (Operands.rev_values st fields [])
            (List.length fields) value Term.rigid rules)
  | Term.VSort Term.VLevel_universe when not st.level_universe -> Term.set_zero
  | Term.VFlex (meta, spine) -> (
      let cell = st.metas.(meta) in
      match cell.Term.solution with
      | Some solution -> force_solution engine st value meta cell solution spine
      | None -> value)
  | Term.VBlocked (id, spine, blocker) ->
      (* Run the match again only once what it waited for has arrived, so
         every repetition makes progress; each one also costs a step. *)
      if blocker >= 0 then
        if st.metas.(blocker).Term.solution = None then value
        else (
          Term.tick st;
          force engine st (reapply engine st id spine))
      else if Term.is_undefined blocker then
        match st.globals.(Term.undefined_function blocker).Term.definition with
        | Term.Function { Term.tree = Some _; _ } ->
            Term.tick st;
            force engine st (reapply engine st id spine)
        | _ -> value
      else value
  | Term.VLevel (constant, atoms) ->
      if List.for_all (fun (atom, _) -> force engine st atom == atom) atoms then
        value
      else
        List.fold_left
          (fun level (atom, offset) ->
            Levels.level_maximum engine st level
              (Levels.level_shift engine st (force engine st atom) offset))
          (Term.VLevel (constant, []))
          atoms
  | _ -> value

let expose_solution engine st value =
  match value with
  | Term.VFlex (meta, spine) -> (
      match st.Term.metas.(meta).Term.solution with
      | Some solution -> solve_spine engine st value meta solution spine
      | None -> value)
  | _ -> value

(* A closed telescope with a syntactic Pi at each application needs no
   reduction to expose its intermediate binders. Those domains were checked
   at declaration time. Open the result under exactly the consumed arguments. *)
let telescope_body ?(local_signature = false) st type_ count =
  match type_ with
  | Term.VPi (_, _, { Term.env = []; body })
    when count >= 2 && count <= 64
         && (st.Term.call_inference = Term.Unique
            || local_signature
               && st.call_inference = Term.Lossy
               && st.retain_calls)
         && st.faces.path < 0 && st.operand_capture = None
         && (not st.scope.reading_line)
         && (not st.scope.reading_endpoint)
         && not (Operands.rewriting_active st) ->
      let rec skip n = function
        | result when n = 0 -> This result
        | Term.Pi (_, _, rest) -> skip (n - 1) rest
        | _ -> Null
      in
      skip (count - 1) body
  | _ -> Null

let applied_type (engine : Operands.engine) st type_ spine =
  let consume type_ = function
    | Term.EApp argument -> (
        let argument = Operands.force_operand st argument in
        Term.tick st;
        match engine.force st type_ with
        | Term.VPi (_, _, closure) -> engine.instantiate st closure argument
        | Term.VDef (id, [ _; _; Term.EApp family; _ ])
          when id = st.Term.faces.path ->
            let family = Operands.force_operand st family in
            engine.apply st family argument
        | _ -> raise Term.Mismatch)
    | Term.EProj _ -> raise Term.Mismatch
  in
  let ordinary () = List.fold_left consume type_ (List.rev spine) in
  let value =
    match spine with
    | Term.EApp argument :: (_ :: _ as rest)
      when List.compare_length_with rest 63 <= 0 -> (
        let count = 1 + List.length rest in
        match telescope_body st type_ count with
        | This body
          when List.for_all (function Term.EApp _ -> true | _ -> false) rest ->
            Term.charge st count;
            let env =
              List.map
                (function
                  | Term.EApp operand -> operand
                  | Term.EProj _ -> raise Term.Mismatch)
                rest
            in
            instantiate_body engine st env body
              (Operands.force_operand st argument)
        | _ -> ordinary ())
    | _ -> ordinary ()
  in
  engine.force st value
