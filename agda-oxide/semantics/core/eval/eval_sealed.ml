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

(* A reduction can open the same recursive record projections in several
   fields. Retain completed calls only while reducing their common parent.
   Neither a solution change nor a new user of the store can see the table. *)
module Calls = struct
  let ways = 8
  let buckets = 16
  let minimum_cost = 512

  (* Exact equality only. Compare a bounded prefix of the argument graph,
     rejecting the candidate if the rest does not share its storage. *)
  let matches st left right =
    let remaining = ref 96 in
    let step () =
      decr remaining;
      !remaining >= 0
    in
    let rec list equal xs ys =
      xs == ys
      ||
      match (xs, ys) with
      | x :: xs, y :: ys -> step () && equal x y && list equal xs ys
      | _ -> false
    in
    let rec same a b =
      a == b
      || step ()
         &&
         match (a, b) with
         | Term.VRigid (x, m), Term.VRigid (y, n)
         | Term.VDef (x, m), Term.VDef (y, n)
         | Term.VFlex (x, m), Term.VFlex (y, n) ->
             x = y && list elim m n
         | Term.VBlocked (x, m, u), Term.VBlocked (y, n, v) ->
             x = y && u = v && list elim m n
         | Term.VCall (x, m, u), Term.VCall (y, n, v) ->
             x = y && list elim m n && same u v
         | Term.VCon (x, m), Term.VCon (y, n) -> x = y && list cell m n
         | Term.VLam (x, m), Term.VLam (y, n) -> x == y && closure m n
         | Term.VPi (x, d, m), Term.VPi (y, e, n) ->
             x == y && same d e && closure m n
         | Term.VLevel (i, []), Term.VLevel (j, []) -> i = j
         | Term.VSort (Term.VUniverse a), Term.VSort (Term.VUniverse b) ->
             same a b
         | _ -> false
    and closure (m : Term.closure) (n : Term.closure) =
      m.body == n.body && list cell m.env n.env
    and cell a b =
      same (Operands.force_operand st a) (Operands.force_operand st b)
    and elim a b =
      match (a, b) with
      | Term.EApp a, Term.EApp b -> cell a b
      | Term.EProj (x, y), Term.EProj (i, j) -> i = x && j = y
      | _ -> false
    in
    let equal = list same left right in
    Term.charge st (97 - !remaining);
    equal

  let slot id = id land (buckets - 1) * ways

  let find st id arguments =
    let scope = st.Term.scope in
    let table = scope.call_reads in
    let rec search index stop =
      if index = stop then Null
      else
        match table.(index) with
        | Null -> Null
        | This entry ->
            let extra = st.depth - entry.Term.call_depth in
            if
              entry.callee = id
              && (extra <= 0
                 || entry.call_bound <= st.max_depth - st.depth - 256)
              && matches st arguments entry.inputs
            then (
              if extra > 0 then
                scope.depth_bound <-
                  max scope.depth_bound (st.depth + entry.call_bound);
              This entry.output)
            else search (index + 1) stop
    in
    if Array.length table = 0 then Null
    else
      let first = slot id in
      search first (first + ways)

  let save st id arguments value =
    let scope = st.Term.scope in
    if Array.length scope.call_reads = 0 then
      scope.call_reads <- Array.make (buckets * ways) Null;
    let table = scope.call_reads in
    let start = slot id in
    Array.blit table start table (start + 1) (ways - 1);
    table.(start) <-
      This
        {
          Term.callee = id;
          inputs = arguments;
          output = value;
          call_depth = st.depth;
          call_bound = max 255 (scope.depth_bound - st.depth);
        }

  let within st (reduce @ local) =
    let scope = st.Term.scope in
    scope.reducing <- true;
    let clear () =
      scope.reducing <- false;
      scope.call_reads <- [||]
    in
    match reduce () with
    | result ->
        clear ();
        result
    | exception error ->
        clear ();
        raise error
end

let rec global_value (engine : Operands.engine) st id =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.constant = Some value; _ } -> value
  | Term.Function _ -> apply_global engine st id []
  | Term.Primitive Term.Level_zero -> Term.zero_level
  | Term.Axiom when Operands.rewriting_active st ->
      Rewriting.rewrite engine st id [] (Term.VDef (id, []))
  | _ -> Term.VDef (id, [])

and apply_global (engine : Operands.engine) st id arguments =
  let definition = st.Term.globals.(id).Term.definition in
  let value =
    match definition with
    | Term.Function _
      when st.call_inference = Term.Lossy
           && arguments <> [] && st.operand_capture = None
           && (not st.scope.reading_line)
           && not (Operands.rewriting_active st) -> (
        if not st.scope.reducing then
          Calls.within st (fun () ->
              apply_definition engine st id definition arguments)
        else
          match Calls.find st id arguments with
          | This value -> value
          | Null ->
              let before = st.fuel in
              let value = apply_definition engine st id definition arguments in
              if before - st.fuel >= Calls.minimum_cost then
                Calls.save st id arguments value;
              value)
    | _ -> apply_definition engine st id definition arguments
  in
  match definition with
  | Term.Function _
    when st.call_inference <> Term.Unique
         && arguments <> [] && st.operand_capture = None
         && not st.scope.reading_line ->
      Term.charge st (List.length arguments);
      Operands.remember_call st id (Term.spine_of arguments) value
  | _ -> value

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
            | None -> Null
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
      | ( Term.Kan (Term.Unglue { equiv_fun; glue }, _),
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
              | element ->
                  Interval.interval_stuck id arguments [ face; element ]))
      | ( Term.Kan (Term.Unglue_universe { transport; glue }, names),
          level :: face :: family :: _ :: element :: rest ) -> (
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
