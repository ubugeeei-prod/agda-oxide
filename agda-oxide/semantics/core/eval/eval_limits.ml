module Operands = Eval_operands

(* A set bit marks an environment slot read under [depth] binders,
   including arguments of unsolved metas. Bound both the walk and the
   mask. On overflow keep the full environment. *)
let term_slots depth body =
  let rec collect depth remaining mask term =
    if remaining <= 0 then #(0, -1)
    else
      let remaining = remaining - 1 in
      match term with
      | Term.Var index when index >= depth ->
          let slot = index - depth in
          if slot >= Sys.int_size - 1 then #(0, -1)
          else #(remaining, mask lor (1 lsl slot))
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          #(remaining, mask)
      | Term.Proj (value, _, _)
      | Term.Sort
          (Term.Universe value | Term.Proposition value | Term.Strict value) ->
          collect depth remaining mask value
      | Term.App (head, argument) ->
          let #(remaining, mask) = collect depth remaining mask head in
          collect depth remaining mask argument
      | Term.Lam ({ Term.tactic = None; _ }, body) ->
          collect (depth + 1) remaining mask body
      | Term.Pi ({ Term.tactic = None; Term.transport_levels; _ }, domain, body)
        ->
          let #(remaining, mask) =
            match transport_levels with
            | Term.Open_levels (d, c) ->
                let #(remaining, mask) = collect depth remaining mask d in
                collect depth remaining mask c
            | _ -> #(remaining, mask)
          in
          let #(remaining, mask) = collect depth remaining mask domain in
          collect (depth + 1) remaining mask body
      | Term.Lam _ | Term.Pi _ -> #(0, -1)
  in
  let #(_, mask) = collect depth 64 0 body in
  mask

let closure_slots body = term_slots 1 body

(* Only the entry solution state can publish or consume an opening.
   A nested trial can restore that state, but cannot publish a speculative
   result under the same counter. Globals are fixed during one operand
   evaluation or conversion. *)
let with_record_lines st (check @ local) =
  let cache = st.Term.scope in
  if
    cache.Term.opening_at < 0 && st.operand_capture = None
    && not (Operands.rewriting_active st)
  then (
    (* A translated read peak from an earlier comparison can be near the
       depth limit. No entry survives into this scope. Start at the top
       of the current block, then propagate the peak on both exits. *)
    let outer = cache.depth_bound in
    cache.depth_bound <- st.depth lor 255;
    let previous = cache.call_reads in
    cache.call_reads <- [||];
    cache.opening_at <- st.solved;
    cache.bounds_at <- st.solved;
    (* Only large comparisons justify inspecting captured graphs. *)
    cache.capture_after <- st.fuel - 4096;
    let clear () =
      cache.depth_bound <- max outer cache.depth_bound;
      cache.call_reads <- previous;
      cache.opening_at <- -1;
      cache.bounds_at <- -1;
      cache.capture_after <- -1;
      cache.flexible_scrutinee <- Null;
      if Array.length cache.captures <> 0 then cache.captures <- [||];
      if Array.length cache.body_pairs <> 0 then cache.body_pairs <- [||];
      cache.bounds <- None;
      cache.solved_bounds <- Null;
      cache.function_lines <- Null;
      cache.nonvariant <- [||];
      if cache.line_count > 0 then
        Array.fill cache.lines 0
          (min cache.line_count (Array.length cache.lines))
          None;
      cache.line_count <- 0
    in
    match check () with
    | result ->
        clear ();
        result
    | exception error ->
        clear ();
        raise error)
  else check ()

(* A callback inside the scope can temporarily capture syntax. *)
let[@inline] [@zero_alloc] can_reuse_opening st =
  st.Term.scope.opening_at = st.solved
  && (not st.scope.reading_line)
  && st.operand_capture = None
  && not (Operands.rewriting_active st)

(* Save the enclosing table for rollback. Start with private scratch
   and let a long walk borrow the full table for this solution state.
   Never enable line openings or other observations here. *)
let with_fresh_bounds st (read @ local) =
  let scope = st.Term.scope in
  let at = scope.bounds_at in
  let saved = scope.bounds in
  scope.bounds_at <- st.solved;
  scope.bounds <- None;
  let restore () =
    scope.bounds_at <- at;
    scope.bounds <- saved
  in
  match read () with
  | result ->
      restore ();
      result
  | exception error ->
      restore ();
      raise error

(* A sparse rename borrows a table if a solve disabled the enclosing one. *)
let with_transport_bounds st (read @ local) =
  let at = st.Term.scope.bounds_at in
  if at < 0 || at = st.solved then read () else with_fresh_bounds st read

(* Opening a family and closing its components can revisit the same
   subtree. A solve disables the enclosing table. In unique inference
   wait for the same warmup as component checks inside a comparison. *)
let[@inline] with_line_bounds st (read @ local) =
  let at = st.Term.scope.bounds_at in
  if
    at = st.solved || st.operand_capture <> None || Operands.rewriting_active st
  then read ()
  else
    match st.call_inference with
    | Term.Lossy -> with_fresh_bounds st read
    | Term.Unique when at < 0 || st.fuel <= st.scope.capture_after ->
        with_fresh_bounds st read
    | Term.Unique | Term.Marked _ -> read ()

(* Each four-way bucket has two queues growing from opposite ends. A
   stream of freshly rebuilt wrappers cannot evict the two most recent
   costly subtrees. Each queue can borrow unused slots from the other.
   Bounds start at zero, so their complements encode the costly queue
   without another array. A literal is an empty key, never a publication. *)
let[@inline] push_bound keys bounds slot value level work =
  let costly = work >= 64 in
  let start = if costly then slot + 3 else slot in
  let step = if costly then -1 else 1 in
  let same i =
    bounds.(i) < 0 = costly
    && match keys.(i) with Term.VLit _ -> false | _ -> true
  in
  let available i =
    bounds.(i) < 0 = costly
    || match keys.(i) with Term.VLit _ -> true | _ -> false
  in
  let move i =
    keys.(i + step) <- keys.(i);
    bounds.(i + step) <- bounds.(i)
  in
  if same start then (
    let next = start + step in
    let third = next + step in
    if same next && available third then (
      if same third && available (third + step) then move third;
      move next);
    move start);
  keys.(start) <- value;
  bounds.(start) <- (if costly then lnot level else level)

(* A solve disables the comparison's entry table. Preserve the delay and
   the private four-slot bucket on each line. Only a full table can pass
   to a later line in the very same solution state. A trial can restore
   an earlier solve count and then assign the meta differently. *)
let line_table st count =
  let cache = st.Term.scope in
  let fresh () =
    (Array.make count (Term.VLit (Term.Nat 0)), Array.make count 0)
  in
  if
    count = 256 && cache.opening_at >= 0
    && cache.opening_at < st.solved
    && st.fuel <= cache.capture_after
    && st.call_inference = Term.Unique
    && st.operand_capture = None
    && not (Operands.rewriting_active st)
  then (
    match cache.solved_bounds with
    | This (solved, epoch, pair)
      when solved = st.solved && epoch = st.retractions ->
        pair
    | _ ->
        let pair = fresh () in
        cache.solved_bounds <- This (st.solved, st.retractions, pair);
        pair)
  else fresh ()

(* A single query describes both liveness and the answer needed.
   Keep the two common maximum queries allocation-free. *)
type bound_query = Rigid | Transport | Component of int

exception Outside_component

let[@inline] include_level query bound level =
  match query with
  | Component size when level > size -> raise_notrace Outside_component
  | _ -> Int.max bound level

(* A bare variable has no eliminations and forcing it is the identity.
   Count the visit, including the depth peak, even without a walker. *)
let[@inline] bare_bound st level =
  Term.tick st;
  Term.enter st;
  st.depth <- st.depth - 1;
  Int.max 0 (level + 1)

(* One more than the largest level of a rigid variable in [value], or 0. *)
let rec rigid_bound (engine : Operands.engine) st value =
  variable_bound engine st false value

(* Only the line being opened can refer to the fresh point. Keep the
   full traversal for uniform face tests, which inspect existing levels. *)
and transport_bound (engine : Operands.engine) st family =
  let live =
    st.Term.operand_capture = None && not (Operands.rewriting_active st)
  in
  variable_bound engine st live family

(* A fresh table inside a unique line must not turn a component test
   into a full traversal. Consult the enclosing comparison's stamp so
   a hit above the ceiling stops at the same point as a live variable.
   Only completed subtrees publish bounds. *)
and component_fits (engine : Operands.engine) st size value =
  match value with
  | Term.VRigid (level, []) -> bare_bound st level <= size
  | _ -> component_walk engine st size value

and component_walk (engine : Operands.engine) st size value =
  let at =
    match st.Term.call_inference with
    | Term.Unique -> st.scope.opening_at
    | Term.Lossy | Term.Marked _ -> st.scope.bounds_at
  in
  if
    at < 0 || at = st.solved
    || st.fuel > st.scope.capture_after
    || st.operand_capture <> None
    || Operands.rewriting_active st
  then transport_bound engine st value <= size
  else
    let depth = st.depth in
    match walk_bound engine st (Component size) value with
    | bound -> bound <= size
    | exception Outside_component ->
        Term.restore_depth st depth;
        false

and variable_bound (engine : Operands.engine) st live value =
  match value with
  | Term.VRigid (level, []) -> bare_bound st level
  | _ -> walk_bound engine st (if live then Transport else Rigid) value

and walk_bound (engine : Operands.engine) st query value =
  (* A traversal can skip a subtree once it has contributed to the
     running maximum. To share across traversals, store its own bound
     computed from zero, never the maximum of preceding siblings. *)
  (* The traversal borrows these cursors. Only the tables they point to
     can outlive it. Keep the list loops local to the recursive group. *)
  let remaining = stack_ { contents = 256 }
  and seen = stack_ { contents = [||] }
  and levels = stack_ { contents = [||] } in
  let cache = st.Term.scope in
  (if query <> Rigid && cache.Term.bounds_at = st.solved then
     match cache.bounds with
     | Some (keys, bounds) ->
         remaining := 0;
         seen := keys;
         levels := bounds
     | None ->
         if
           st.call_inference = Term.Unique
           && cache.opening_at >= 0
           && cache.opening_at < st.solved
           && st.fuel <= cache.capture_after
         then remaining := 32);
  (* Only a warm shared walk after a solve can start before visit 257.
     Give it one four-way bucket. Switch to the full table once a walk
     spends more than 256 steps. An enclosing miss still holds its
     original pair and cannot publish into the replacement. *)
  let grow_at = st.fuel - 256 in
  let start () =
    if query <> Rigid && cache.bounds_at = st.solved then (
      let count =
        if st.call_inference = Term.Lossy then 1024
        else if st.fuel >= grow_at then 4
        else 256
      in
      let keys, bounds =
        match cache.bounds with
        | Some ((keys, _) as pair) when Array.length keys >= count -> pair
        | _ ->
            let pair = line_table st count in
            cache.bounds <- Some pair;
            pair
      in
      seen := keys;
      levels := bounds)
    else (
      seen := Array.make 256 (Term.VLit (Term.Nat 0));
      levels := [||])
  in
  let rec find keys value i stop =
    if i = stop then -1
    else if keys.(i) == value then i
    else find keys value (i + 1) stop
  in
  let rec go bound value =
    Term.tick st;
    Term.enter st;
    let bound =
      if !remaining > 0 then (
        decr remaining;
        visit bound value)
      else (
        if
          Array.length !seen = 0
          || (Array.length !levels = 4 && st.fuel < grow_at)
        then start ();
        if Array.length !levels <> 0 then (
          (* Forcing a retained call immediately forces its result. A
             bare transported field is different: [visit] reads its spine
             without forcing, so it cannot share that key. *)
          let value =
            match value with
            | Term.VCall (_, _, Term.VField_transport _) -> value
            | Term.VCall _ when query <> Rigid -> value
            | Term.VCall (_, _, result) -> result
            | _ -> value
          in
          (* Probe all four entries before walking. Only a completed walk
             reveals its cost. Leaves cannot save a step on a later visit. *)
          match value with
          | Term.VRigid (_, [])
          | Term.VDef (_, [])
          | Term.VLit _
          | Term.VCon (_, []) ->
              visit bound value
          | _ ->
              let keys = !seen and bounds = !levels in
              let slot =
                if Array.length keys = 4 then 0
                else Hashtbl.hash value land ((Array.length keys / 4) - 1) * 4
              in
              let hit = find keys value slot (slot + 4) in
              if hit >= 0 then
                let level = bounds.(hit) in
                include_level query bound
                  (if level < 0 then lnot level else level)
              else
                let before = st.fuel in
                let result = visit 0 value in
                let work = before - st.fuel in
                (* The single bucket only keeps subtrees costing at
                   least eight steps, including the root. *)
                if work > 0 && (Array.length keys > 4 || work >= 7) then
                  push_bound keys bounds slot value result work;
                Int.max bound result)
        else
          let index = Hashtbl.hash value land 255 in
          if !seen.(index) == value then bound
          else
            let result = visit bound value in
            !seen.(index) <- value;
            result)
    in
    st.depth <- st.depth - 1;
    bound
  and visit bound value =
    (* A retained call applies a closed definition to its arguments, so
       they bound every free variable of its image. A live bound may
       exceed the image's own bound, which only widens the opened line.
       Still force a transported field to expose an incomplete one. *)
    match value with
    | Term.VRigid (level, []) -> include_level query bound (level + 1)
    | Term.VCall (_, spine, result)
      when query <> Rigid
           && match result with Term.VField_transport _ -> false | _ -> true ->
        spine_bound bound spine
    | _ -> visit_forced bound value
  and visit_forced bound value =
    (* The original transport and its eliminations bound every free
       variable in the projected function. Keep the body suspended. *)
    let value =
      match value with
      | Term.VField_transport _ -> value
      | _ -> engine.force st value
    in
    match value with
    | Term.VCall _ | Term.VPending _ -> assert false
    | Term.VField_transport (_, spine) -> spine_bound bound spine
    | Term.VRigid (level, spine) ->
        spine_bound (include_level query bound (level + 1)) spine
    | Term.VFlex (_, spine) | Term.VDef (_, spine) | Term.VBlocked (_, spine, _)
      ->
        spine_bound bound spine
    | Term.VCon (_, fields) -> cells bound fields
    | Term.VLam (binder, closure) -> captured bound binder closure
    | Term.VPi (binder, domain, closure) ->
        captured (go bound domain) binder closure
    | Term.VSort
        (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
        go bound level
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          )
    | Term.VLit _ ->
        bound
    | Term.VLevel (_, atoms) -> atoms_bound bound atoms
  and atoms_bound bound = function
    | [] -> bound
    | (atom, _) :: more -> atoms_bound (go bound atom) more
  and captured bound binder closure =
    if
      query <> Rigid && binder.Term.tactic = None
      &&
      match binder.transport_levels with
      | Term.Open_levels _ -> false
      | _ -> true
    then slots bound (closure_slots closure.Term.body) closure.env
    else slots bound (-1) closure.env
  and cells bound = function
    | [] -> bound
    | head :: tail -> cells (go_cell bound head) tail
  and go_cell bound cell =
    match Operands.force_operand st cell with
    | Term.VRigid (level, []) when !remaining > 0 ->
        decr remaining;
        include_level query bound (bare_bound st level)
    | value -> go bound value
  and slots bound mask env =
    match (mask, env) with
    | 0, _ | _, [] -> bound
    | _, _ :: tail when mask land 1 = 0 -> slots bound (mask lsr 1) tail
    | _, head :: tail ->
        (* Visit the first live variable of an identity suffix normally.
           Its level dominates every later cell, even with a sparse mask.
           Arithmetic shift keeps the all-live mask at -1. *)
        let bound = go_cell bound head in
        if mask = 1 || Operands.Identity_environment.is_shared env then bound
        else slots bound (mask asr 1) tail
  and spine_bound bound = function
    | [] -> bound
    | Term.EApp cell :: more -> spine_bound (go_cell bound cell) more
    | Term.EProj _ :: more -> spine_bound bound more
  in
  go 0 value [@nontail]

(* A lossy reduction can open the same projections in several fields.
   Keep completed calls inside the enclosing evaluation. A changed
   solution state can only borrow a fresh table for a single reduction. *)
module Calls = struct
  let ways = 3
  let buckets = 64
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
         (* Natural arithmetic can rebuild the same small literal in a
            fresh cell. Compare only fixed-size inputs here. *)
         | Term.VLit (Term.Nat x), Term.VLit (Term.Nat y) -> x = y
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

  (* Global indices are nonnegative. Reserve the negative keys for
     solved metavariables, so calls inside a solution cannot evict it. *)
  let solution_key meta = lnot meta
  let solution_buckets = 32
  let slots = (buckets * ways) + (solution_buckets * 2)

  let bucket id =
    if id < 0 then
      #((buckets * ways) + (lnot id land (solution_buckets - 1) * 2), 2)
    else
      (* Fold four six-bit groups into the bucket. Looking only at the
         low twelve bits puts every 4096th declaration in the same set
         across large imports. The full id still decides a hit. *)
      let folded = id lxor (id lsr 12) in
      let key = folded lxor (folded lsr 6) in
      #(key land (buckets - 1) * ways, ways)

  let search_at st table first ways id arguments =
    let scope = st.Term.scope in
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
    if Array.length table = 0 then Null else search first (first + ways)

  let find st id arguments =
    let #(first, ways) = bucket id in
    search_at st st.Term.scope.call_reads first ways id arguments

  let insert_at st table start ways id arguments value =
    let scope = st.Term.scope in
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

  let save st id arguments value =
    let scope = st.Term.scope in
    if Array.length scope.call_reads = 0 then
      scope.call_reads <- Array.make slots Null;
    let #(start, ways) = bucket id in
    insert_at st scope.call_reads start ways id arguments value

  (* Sibling operands share a single fixed assignment state. An existing
     reduction or conversion already owns the table in its own scope. *)
  let[@inline] needs_expression_scope st =
    st.Term.call_inference = Term.Lossy
    && (not st.scope.reducing)
    && st.scope.opening_at <> st.solved
    && (not st.scope.reading_line)
    && st.operand_capture = None
    && not (Operands.rewriting_active st)

  let within st (reduce @ local) =
    let scope = st.Term.scope in
    let previous = scope.call_reads in
    scope.call_reads <- [||];
    scope.reducing <- true;
    let clear () =
      scope.reducing <- false;
      scope.call_reads <- previous
    in
    match with_line_bounds st reduce with
    | result ->
        clear ();
        result
    | exception error ->
        clear ();
        raise error
end

(* Lossy checking of one declaration evaluates the same expensive call
   in many separate reductions, between which assignments end each
   reduction's own table. Agda shares such a call as an unevaluated
   term. Keep the completed results costing at least [minimum_cost]
   steps until the declaration ends or a retraction makes them stale.
   Decision 2331. *)
module Retained = struct
  let minimum_cost = 16_384
  let buckets = 128
  let ways = 4

  (* Nested calls of a retained one are saved first. Give each callee
     its own bucket where possible so they rarely evict their caller. *)
  let[@inline] start id = id lxor (id lsr 7) land (buckets - 1) * ways

  let find st id arguments =
    let scope = st.Term.scope in
    if scope.retained_at <> st.retractions then Null
    else
      match Calls.search_at st scope.retained (start id) ways id arguments with
      | This value ->
          Term.tick st;
          This value
      | Null -> Null

  (* [epoch] is the retraction count when the evaluation started. *)
  let save st ~epoch id arguments value =
    let scope = st.Term.scope in
    if epoch = st.retractions then (
      if scope.retained_at <> epoch || Array.length scope.retained = 0 then (
        scope.retained <- Array.make (buckets * ways) Null;
        scope.retained_at <- epoch);
      Calls.insert_at st scope.retained (start id) ways id arguments value)
end
