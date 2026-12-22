module Canonical = Eval_canonical
module Clauses = Eval_clauses
module Faces = Eval_faces
module Interval = Eval_interval
module Levels = Eval_levels
module Naturals = Eval_naturals
module Operands = Eval_operands
module Primitives = Eval_primitives
module Rewriting = Eval_rewriting
module Transport = Eval_transport

(* Reinstalling the same immutable tree may produce a fresh call plan.
   Keep promotion local to this evaluator and keyed by the original tree. *)
let family_plan cache id tree =
  let slot = id land 15 in
  match cache.Term.slots.(slot) with
  | Some plan as saved when plan.Term.tree == tree -> saved
  | Some _ -> None
  | None ->
      let saved = Some { Term.tree; Term.calls = 0; Term.native = None } in
      cache.slots.(slot) <- saved;
      saved

(* The installed leaf witnesses one reduction. Always check native results
   before looking up the chosen global in the current kernel state. *)
let select_family cache plan no yes high =
  let module WordSelect = Word_select in
  let target = if high then yes else no in
  cache.Term.hits <- cache.Term.hits + 1;
  if cache.mode = Term.Native && plan.Term.calls < 8 then (
    plan.calls <- plan.calls + 1;
    if plan.calls = 8 then
      plan.native <- WordSelect.compile ~if_false:no ~if_true:yes);
  match plan.native with
  | None -> target
  | Some code ->
      let proposed = WordSelect.call code high in
      if proposed = target then (
        cache.native_hits <- cache.native_hits + 1;
        proposed)
      else -1

let family_target st cache id tree = function
  | Term.VCon (constructor, [])
    when (not st.Term.rewriting.constructor_heads)
         && (constructor = st.bool_false || constructor = st.bool_true) -> (
      let global = st.globals.(id) in
      match (global.Term.call_plan, global.type_) with
      | ( Term.Family_call { source; data; no; yes },
          Term.Pi (_, Term.Def domain, Term.Sort (Term.Universe _)) )
        when source == tree && data = domain -> (
          let info = Term.constructor_info st constructor in
          if
            info.Term.datatype <> data
            || (info.ordinal <> 0 && info.ordinal <> 1)
          then -1
          else
            match family_plan cache id tree with
            | Some plan -> select_family cache plan no yes (info.ordinal = 1)
            | None -> -1)
      | _ -> -1)
  | _ -> -1

(* Resolve de Bruijn variables to positions in the original argument list or
   the constructor's stored fields. Only Bind and variable aliases are free
   steps of [run]. Each projected arm ends at exactly one Body. *)
module Case_projection = struct
  let limit = 32

  (* Most evaluated definitions have no such leaf. Classify them without
     allocating a symbolic environment on cache collisions. *)
  let rec terminal budget = function
    | (Term.Bind next | Term.Bound (Term.Var _, next)) when budget > 0 ->
        terminal (budget - 1) next
    | tree -> tree

  let returns_variable = function
    | Some (fields, branch) when fields >= 0 && fields <= limit -> (
        match terminal limit branch with
        | Term.Body (Term.Var _) -> true
        | _ -> false)
    | _ -> false

  let compile tree =
    let rec bindings env size arity tree finish =
      match tree with
      | Term.Bind next when size < limit ->
          bindings
            (Term.Argument arity :: env)
            (size + 1) (arity + 1) next finish
      | Term.Bound (Term.Var i, next) when size < limit && i >= 0 && i < size ->
          bindings (List.nth env i :: env) (size + 1) arity next finish
      | _ -> finish env size arity tree
    in
    bindings [] 0 0 tree (fun env size arity -> function
      | Term.Split { slot; data; branches; _ }
        when slot >= 0 && slot < size && Iarray.length branches <= limit -> (
          let arm = function
            | Some (fields, branch) when fields >= 0 && fields <= limit - size
              ->
                let env =
                  List.init fields (fun i -> Term.Constructor_field i) @ env
                in
                bindings env (size + fields) arity branch (fun env size arity ->
                  function
                  | Term.Body (Term.Var i) when i >= 0 && i < size ->
                      Some
                        {
                          Term.arity;
                          Term.fields;
                          Term.result = List.nth env i;
                        }
                  | _ -> None)
            | _ -> None
          in
          match List.nth env (size - 1 - slot) with
          | Term.Argument argument ->
              let arms = Iarray.map arm branches in
              if Iarray.exists Option.is_some arms then
                Some { Term.argument; Term.datatype = data; Term.arms }
              else None
          | Term.Constructor_field _ -> None)
      | _ -> None)

  let plan cache id tree =
    let slot = id land (Array.length cache.Term.trees - 1) in
    if cache.trees.(slot) == tree then cache.plans.(slot)
    else
      let plan =
        match terminal limit tree with
        | Term.Split { branches; _ }
          when Iarray.length branches <= limit
               && Iarray.exists returns_variable branches ->
            compile tree
        | _ -> None
      in
      cache.trees.(slot) <- tree;
      cache.plans.(slot) <- plan;
      plan

  let rec get xs i =
    match xs with
    | [] -> Null
    | x :: rest -> if i = 0 then This x else get rest (i - 1)

  let arm st plan arguments constructor =
    let info = Term.constructor_info st constructor in
    if
      info.Term.datatype <> plan.Term.datatype
      || info.ordinal < 0
      || info.ordinal >= Iarray.length plan.arms
    then Null
    else
      match Iarray.get plan.arms info.ordinal with
      | Some arm
        when arm.Term.fields = info.fields
             && List.compare_length_with arguments arm.arity = 0 ->
          This arm
      | _ -> Null

  let reduce st cache id tree arguments =
    if st.Term.rewriting.constructor_heads || List.is_empty arguments then Null
    else
      match plan cache id tree with
      | None -> Null
      | Some plan -> (
          match get arguments plan.Term.argument with
          | This (Term.VCon (constructor, fields)) -> (
              match arm st plan arguments constructor with
              | This arm
                when List.compare_length_with fields arm.Term.fields = 0 -> (
                  match arm.result with
                  | Term.Argument i -> This (List.nth arguments i)
                  | Term.Constructor_field i ->
                      This (Operands.force_operand st (List.nth fields i)))
              | _ -> Null)
          | This (Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n))
            when st.nat_zero >= 0 && st.nat_suc >= 0 -> (
              let zero = Term.natural_zero n in
              match
                arm st plan arguments (if zero then st.nat_zero else st.nat_suc)
              with
              | This arm when arm.Term.fields = if zero then 0 else 1 -> (
                  match arm.result with
                  | Term.Argument i -> This (List.nth arguments i)
                  | Term.Constructor_field _ ->
                      This (Term.VLit (Term.natural_pred n)))
              | _ -> Null)
          | _ -> Null)
end

module Calls = Eval_limits.Calls
module Retained = Eval_limits.Retained

(* Cubical sessions open the same structure path in separate reductions
   of one declaration. Keep ordinary evaluation for capture, rewriting
   and line readback. Termination also turns off call retention. *)
let[@inline] share_path_calls st =
  st.Term.retain_calls && st.faces.path >= 0 && st.operand_capture = None
  && (not st.scope.reading_line)
  && not (Operands.rewriting_active st)

(* Delay unfolding so comparison can decide equal calls by their arguments. *)
let defers_call st id =
  st.Term.call_inference = Term.Unique
  && Operands.retains_calls st && st.operand_capture = None
  && (not st.scope.reading_line)
  && (not (Operands.rewriting_active st))
  && (let global = st.Term.globals.(id) in
      match
        (global.Term.definition, global.call_plan, global.projection_status)
      with
      (* A projection stays visible to instance keys and record checks. *)
      | ( Term.Function { Term.builtin = None; _ },
          (Term.Ordinary_call | Term.Demand_call _),
          (Term.No_projection | Term.Pattern_projection) ) ->
          true
      | _ -> false)
  && Operands.unfolds_without_matching st id
  && not (Operands.returns_level st id)

(* Whether [count] arguments reach the body of [id]. An under-applied call
   is not deferred: its value is the partial application itself. *)
let saturates st id count =
  let rec binders count = function
    | Term.Bind tree | Term.Bound (_, tree) -> binders (count - 1) tree
    | _ -> count >= 0
  in
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> binders count tree
  | _ -> false

let rec global_value (engine : Operands.engine) st id =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.constant = Some value; _ } -> value
  | Term.Function _ -> apply_global engine st id []
  | Term.Primitive Term.Level_zero -> Term.zero_level
  | Term.Axiom when Operands.rewriting_active st ->
      Rewriting.rewrite engine st id [] (Term.VDef (id, []))
  | _ -> Term.VDef (id, [])

(* Unique mode evaluates many calls without [apply_global]. A session that
   retains calls still records the call whose value it computed. *)
and retain_unique st id first rest value =
  let unfolded = match value with Term.VCall (_, _, v) -> v | _ -> value in
  if
    st.Term.call_inference = Term.Unique
    && Operands.unique_retains st id unfolded
  then Term.VCall (id, Term.spine_of (first :: rest), unfolded)
  else value

(* A call that may skip evaluation, otherwise [apply_global]. *)
and closed_call (engine : Operands.engine) st id arguments =
  match Canonical.shortcut st st.Term.globals.(id) id arguments with
  | This value -> value
  | Null -> apply_global engine st id arguments

and apply_global (engine : Operands.engine) st id arguments =
  (* A pending reduct asks for its own call once, without deferring it. *)
  let forced = st.Term.scope.undeferred = id in
  st.scope.undeferred <- -1;
  if
    (not forced) && defers_call st id && saturates st id (List.length arguments)
  then Operands.deferred_call id arguments
  else
    let definition = st.Term.globals.(id).Term.definition in
    let value = reduce_call engine st id definition arguments in
    match definition with
    | Term.Function _
      when st.call_inference <> Term.Unique
           && arguments <> [] && st.operand_capture = None
           && not st.scope.reading_line ->
        (* A stuck function has already built its application spine. Only
         borrow it when every argument is the original unobserved value,
         in reverse order. A recursive call can have the same head but
         different inputs. Bound the walk before descending the list. *)
        let rec matches remaining spine = function
          | [] -> This spine
          | _ when remaining = 0 -> Null
          | argument :: rest -> (
              match matches (remaining - 1) spine rest with
              | This (Term.EApp cell :: tail)
                when cell.Term.operand_raw == argument ->
                  This tail
              | _ -> Null)
        in
        let fresh () =
          Term.charge st (List.length arguments);
          Term.spine_of arguments
        in
        let spine =
          match value with
          | (Term.VBlocked (head, spine, _) | Term.VDef (head, spine))
            when head = id -> (
              match matches 16 spine arguments with
              | This [] -> spine
              | _ -> fresh ())
          | _ -> fresh ()
        in
        Operands.remember_call st id spine value
    | Term.Function _ -> (
        match arguments with
        | first :: rest -> retain_unique st id first rest value
        | [] -> value)
    | _ -> value

(* Resuming a function already has the exact application spine that
   [arguments_of] reverses. Retain that spine even on a cache hit: the
   cached image may have come from different, equal argument cells.
   Keep the charged rebuild for unbounded inputs. *)
and resume (engine : Operands.engine) st id spine =
  let arguments = Operands.arguments_of st spine in
  let definition = st.Term.globals.(id).Term.definition in
  match definition with
  | Term.Function _
    when st.call_inference = Term.Lossy
         && st.operand_capture = None
         && (not st.scope.reading_line)
         && (not (Operands.rewriting_active st))
         && spine <> []
         && List.compare_length_with spine 32 <= 0 ->
      let value = reduce_call engine st id definition arguments in
      Operands.remember_call st id spine value
  | _ -> apply_global engine st id arguments

and reduce_call (engine : Operands.engine) st id definition arguments =
  match definition with
  | Term.Function _
    when st.call_inference = Term.Lossy
         && arguments <> [] && st.operand_capture = None
         && (not st.scope.reading_line)
         && not (Operands.rewriting_active st) -> (
      match Retained.find st id arguments with
      | This value -> value
      | Null ->
          let epoch = st.retractions and start = st.fuel in
          let value =
            if (not st.scope.reducing) && st.scope.opening_at <> st.solved then
              Calls.within st (fun () ->
                  apply_definition engine st id definition arguments)
            else
              match Calls.find st id arguments with
              | This value -> value
              | Null ->
                  let before = st.fuel in
                  let value =
                    apply_definition engine st id definition arguments
                  in
                  if before - st.fuel >= Calls.minimum_cost then
                    Calls.save st id arguments value;
                  value
          in
          if start - st.fuel >= Retained.minimum_cost then
            Retained.save st ~epoch id arguments value;
          value)
  | Term.Function _
    when st.call_inference = Term.Unique
         && arguments <> [] && share_path_calls st -> (
      (* Keep unique results separate from lossy ones. Both share the
         declaration lifetime and retraction checks of [Retained]. *)
      let key = max_int - id in
      match Retained.find st key arguments with
      | This value -> value
      | Null ->
          let epoch = st.retractions and before = st.fuel in
          let value = apply_definition engine st id definition arguments in
          if before - st.fuel < 1024 then value
          else
            (* Keep a computed transport visible. A lambda or constructor
               can also stand for a structure over a variable. Preserve its
               application on a rigid first argument or during a line
               comparison, keeping ordinary closed computations direct.
               A short spine bounds the free variables of the image even
               when that image contains an entire structure equivalence. *)
            let value =
              match value with
              | (Term.VLam _ | Term.VCon (_, _ :: _))
                when List.compare_length_with arguments 24 <= 0
                     && (st.scope.opening_at >= 0
                        ||
                        match arguments with
                        | Term.VRigid _ :: _ -> true
                        | _ -> false) ->
                  Term.VCall (id, Term.spine_of arguments, value)
              | Term.VDef (head, _ :: _)
                when head <> st.faces.transport
                     && List.compare_length_with arguments 24 <= 0 ->
                  Term.VCall (id, Term.spine_of arguments, value)
              | _ -> value
            in
            Retained.save st ~epoch key arguments value;
            value)
  | _ -> apply_definition engine st id definition arguments

and apply_definition (engine : Operands.engine) st id definition arguments =
  match definition with
  | Term.Function fn -> (
      match fn.Term.tree with
      | None ->
          Rewriting.stuck_run engine st id arguments
            (Term.VBlocked (id, Term.spine_of arguments, Term.undefined id))
      | Some tree -> (
          let fast =
            match fn.builtin with
            | Some builtin ->
                Naturals.builtin_nat engine st id builtin arguments
            | None -> Canonical.shortcut st st.Term.globals.(id) id arguments
          in
          match fast with
          | This value -> value
          | Null ->
              Term.enter st;
              let value =
                match (st.Term.evaluation, arguments) with
                | Term.Projections cache, _ -> (
                    match Case_projection.reduce st cache id tree arguments with
                    | Null ->
                        Clauses.run engine st id tree [] 0 arguments arguments
                    | This value ->
                        Term.tick st;
                        cache.Term.reductions <- cache.reductions + 1;
                        value)
                | Term.Families cache, [ first ] ->
                    let target = family_target st cache id tree first in
                    if target < 0 then
                      Clauses.run engine st id tree [] 0 arguments arguments
                    else (
                      Term.tick st;
                      global_value engine st target)
                | _ -> Clauses.run engine st id tree [] 0 arguments arguments
              in
              st.depth <- st.depth - 1;
              value))
  | Term.Primitive primitive -> (
      match (primitive, arguments) with
      | Term.Level_suc, [ level ] -> Levels.level_successor engine st level
      | Term.Level_max, [ left; right ] ->
          Levels.level_maximum engine st left right
      | Term.Level_zero, [] -> Term.zero_level
      | Term.Strict strict, _ ->
          Primitives.apply_strict engine st id strict arguments
      | Term.Text_operation operation, _ ->
          Primitives.apply_text engine st id operation arguments
      | Term.Word_operation operation, _ ->
          Primitives.apply_word engine st id operation arguments
      | Term.Float_operation operation, _ ->
          Primitives.apply_float engine st id operation arguments
      | Term.Name_operation operation, _ ->
          Primitives.apply_name engine st id operation arguments
      | Term.Conversion_injective (_, refl), _ ->
          Interval.apply_injective engine st id refl arguments
      | Term.Erase_equality refl, [ _; _; left; right; _ ] -> (
          match Interval.erase_endpoints engine st left right with
          | Rewriting.Matched -> Term.VCon (refl, [])
          | Rewriting.Waiting blocker ->
              Term.VBlocked (id, Term.spine_of arguments, blocker)
          | Rewriting.Unmatched | Rewriting.Undecided ->
              Term.VBlocked (id, Term.spine_of arguments, Term.rigid))
      | (Term.Interval_min | Term.Interval_max), [ left; right ] ->
          Interval.interval_connection engine st id primitive left right
            arguments
      | Term.Interval_negation names, [ operand ] ->
          Interval.interval_negation engine st id names operand arguments
      | Term.Sub_out inclusion, _ :: _ :: face :: partial :: element :: rest ->
          Interval.sub_out engine st id inclusion face partial element rest
            arguments
      | Term.Path_apply, _ :: _ :: left :: right :: path :: point :: rest ->
          Interval.path_apply engine st id left right path point rest arguments
      | ( Term.Partial_union _,
          level :: left_face :: right_face :: family :: left :: right :: rest )
        ->
          (* The proof of [IsOne] that a partial element is applied to is
             irrelevant, so a stuck union keeps the canonical one. *)
          let rest, arguments =
            match rest with
            | _ :: later ->
                let rest = Term.VDef (Term.erased, []) :: later in
                ( rest,
                  level :: left_face :: right_face :: family :: left :: right
                  :: rest )
            | [] -> (rest, arguments)
          in
          Interval.partial_union engine st id left_face right_face left right
            rest arguments
      | Term.Kan (Term.Face_forall, names), [ line ] ->
          Interval.face_forall engine st id names line arguments
      | Term.Kan (Term.Glue_type _, _), _ :: _ :: _ :: face :: side :: _ :: rest
      | ( Term.Kan (Term.Glue _, _),
          _ :: _ :: _ :: face :: _ :: _ :: side :: _ :: rest )
      | ( Term.Kan (Term.Glue_universe _, _),
          _ :: face :: _ :: _ :: side :: _ :: rest ) -> (
          let face = engine.force st face in
          match Interval.interval_endpoint st face with
          | Some Term.Interval_one ->
              engine.apply_all st
                (engine.apply st side (Term.VDef (Term.erased, [])))
                rest
          | _ -> Interval.interval_stuck id arguments [ face ])
      | ( Term.Kan (Term.Unglue { equiv_fun; glue }, names),
          la :: lt :: base :: face :: family :: equiv :: element :: rest ) -> (
          let face = engine.force st face in
          match Interval.interval_endpoint st face with
          | Some Term.Interval_one ->
              engine.apply_all st
                (Interval.glue_image engine st equiv_fun la lt base family equiv
                   element)
                rest
          | _ -> (
              match engine.force st element with
              | Term.VDef (head, [ Term.EApp base; _; _; _; _; _; _; _ ])
                when head = glue ->
                  let base = Operands.force_operand st base in
                  engine.apply_all st base rest
              | Term.VDef
                  ( h,
                    [ Term.EApp x; Term.EApp u; Term.EApp psi; Term.EApp ty; _ ]
                  )
                when h = st.faces.hcomp && h >= 0 && st.operand_capture = None
                     && (not (Operands.rewriting_active st))
                     && Interval.path_transport_ready st names
                     && Eval_function.glue_domain st
                          (engine.force st (Operands.force_operand st ty)) ->
                  let force x = Operands.force_operand st x in
                  let result =
                    Eval_fibres.unglue_box engine st id names
                      (Equivalence (equiv_fun, lt, equiv))
                      la face family base (force psi) (force u) (force x)
                  in
                  engine.apply_all st result rest
              | Term.VDef
                  (head, [ Term.EApp base; Term.EApp psi; Term.EApp family; _ ])
                as element
                when head = st.faces.transport && st.operand_capture = None
                     && (match st.universe_kit with
                        | Some { extension = Some ext; _ } -> id = ext.unglue
                        | _ -> false)
                     && not (Operands.rewriting_active st) -> (
                  let family =
                    engine.force st (Operands.force_operand st family)
                  in
                  let #(size, line) = engine.open_record_line st family in
                  match
                    Transport.try_uniform_glue ~unglue:true engine st head names
                      size line
                      ~face:(Operands.force_operand st psi)
                      ~base:(Operands.force_operand st base)
                  with
                  | Some v -> engine.apply_all st v rest
                  | None ->
                      Interval.interval_stuck id arguments [ face; element ])
              | element ->
                  Interval.interval_stuck id arguments [ face; element ]))
      | ( Term.Kan (Term.Unglue_universe { transport; glue }, names),
          level :: face :: family :: sub :: element :: rest ) -> (
          let face = engine.force st face in
          match Interval.interval_endpoint st face with
          | Some Term.Interval_one ->
              engine.apply_all st
                (Interval.transport_back engine st names transport level family
                   element)
                rest
          | _ -> (
              match engine.force st element with
              | Term.VDef (head, [ Term.EApp base; _; _; _; _; _ ])
                when head = glue ->
                  let base = Operands.force_operand st base in
                  engine.apply_all st base rest
              | Term.VDef
                  ( h,
                    [ Term.EApp x; Term.EApp u; Term.EApp psi; Term.EApp ty; _ ]
                  ) as element
                when h = st.faces.hcomp && h >= 0 && st.faces.union >= 0
                     && st.universe_kit <> None && st.operand_capture = None
                     && (not (Operands.rewriting_active st))
                     && Interval.path_transport_ready st names -> (
                  let force x = Operands.force_operand st x in
                  match engine.force st (force ty) with
                  | Term.VDef
                      (op, [ Term.EApp carrier; _; _; Term.EApp sort; _ ])
                    when h = op
                         &&
                         match engine.force st (force sort) with
                         | Term.VSort (Term.VUniverse _) -> true
                         | _ -> false ->
                      let result =
                        Eval_fibres.unglue_box engine st id names
                          (Reversed (transport, sub))
                          level face family (force carrier) (force psi)
                          (force u) (force x)
                      in
                      engine.apply_all st result rest
                  | _ -> Interval.interval_stuck id arguments [ face; element ])
              | Term.VDef
                  (head, [ Term.EApp base; Term.EApp psi; Term.EApp family; _ ])
                as element
                when head = transport && st.universe_kit <> None
                     && st.operand_capture = None
                     && not (Operands.rewriting_active st) -> (
                  let family =
                    engine.force st (Operands.force_operand st family)
                  in
                  let #(size, line) = engine.open_record_line st family in
                  match
                    Transport.try_uniform_glue ~eliminate:true engine st
                      transport names size line
                      ~face:(Operands.force_operand st psi)
                      ~base:(Operands.force_operand st base)
                  with
                  | Some v -> engine.apply_all st v rest
                  | None ->
                      Interval.interval_stuck id arguments [ face; element ])
              | element ->
                  Interval.interval_stuck id arguments [ face; element ]))
      | ( Term.Kan (Term.Transport, names),
          level :: family :: face :: base :: rest ) ->
          Transport.transport engine st id names level family face base rest
            arguments
      | ( Term.Kan (Term.Homogeneous_composition, names),
          level :: type_ :: face :: sides :: base :: rest ) ->
          Faces.composition engine st id names level type_ face sides base rest
            arguments
      | ( Term.Kan (Term.Composition { transport; composition }, names),
          level :: family :: face :: sides :: base :: rest ) ->
          Faces.heterogeneous_composition engine st ~transport ~composition
            names level family face sides base rest
      | _ -> Term.VDef (id, Term.spine_of arguments))
  | Term.Axiom | Term.Datatype _ ->
      Rewriting.stuck_run engine st id arguments
        (Term.VDef (id, Term.spine_of arguments))
  | Term.Constructor _ ->
      raise (Term.Internal "constructor used as a definition")

(* A call the direct case entry must leave to [closed_call]: inference
   from calls, a deferred call, or one that may skip evaluation. *)
let[@inline] indirect_call st id global =
  st.Term.call_inference <> Term.Unique
  || share_path_calls st || defers_call st id || Canonical.qualifies global

(* Termination checking passed for the function: a call with closed
   arguments may then skip evaluation when its result type has a single
   constructor without fields. *)
let record_checked = Canonical.record_checked
