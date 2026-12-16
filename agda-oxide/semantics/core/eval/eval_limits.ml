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
    cache.opening_at <- st.solved;
    cache.bounds_at <- st.solved;
    (* Only large comparisons justify inspecting captured graphs. *)
    cache.capture_after <- st.fuel - 4096;
    let clear () =
      cache.opening_at <- -1;
      cache.bounds_at <- -1;
      cache.capture_after <- -1;
      cache.flexible_scrutinee <- Null;
      cache.captures <- [||];
      cache.bounds <- None;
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

(* Isolate the bounds of a read-only operation. Never enable line
   openings or other observations here. *)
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
   subtree. A lossy comparison may solve a meta before transporting.
   Keep the old table for rollback and borrow a fresh one for the line
   whenever the current solutions differ. *)
let[@inline] with_line_bounds st (read @ local) =
  let at = st.Term.scope.bounds_at in
  if
    at = st.solved || st.operand_capture <> None || Operands.rewriting_active st
  then read ()
  else
    match st.call_inference with
    | Term.Lossy -> with_fresh_bounds st read
    | Term.Unique when at < 0 -> with_fresh_bounds st read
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

and variable_bound (engine : Operands.engine) st live value =
  (* A traversal can skip a subtree once it has contributed to the
     running maximum. To share across traversals, store its own bound
     computed from zero, never the maximum of preceding siblings. *)
  let remaining = ref 256 and seen = ref [||] and levels = ref [||] in
  let cache = st.Term.scope in
  (if live && cache.Term.bounds_at = st.solved then
     match cache.bounds with
     | Some (keys, bounds) ->
         remaining := 0;
         seen := keys;
         levels := bounds
     | None -> ());
  let start () =
    if live && cache.bounds_at = st.solved then (
      let keys, bounds =
        match cache.bounds with
        | Some pair -> pair
        | None ->
            let pair =
              (Array.make 256 (Term.VLit (Term.Nat 0)), Array.make 256 0)
            in
            cache.bounds <- Some pair;
            pair
      in
      seen := keys;
      levels := bounds)
    else seen := Array.make 256 (Term.VLit (Term.Nat 0))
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
        if Array.length !seen = 0 then start ();
        if Array.length !levels <> 0 then (
          (* Forcing a retained call immediately forces its result. A
             bare transported field is different: [visit] reads its spine
             without forcing, so it cannot share that key. *)
          let value =
            match value with
            | Term.VCall (_, _, Term.VField_transport _) -> value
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
              let slot = Hashtbl.hash value land 63 * 4 in
              let hit = find keys value slot (slot + 4) in
              if hit >= 0 then
                let level = bounds.(hit) in
                Int.max bound (if level < 0 then lnot level else level)
              else
                let before = st.fuel in
                let result = visit 0 value in
                if st.fuel < before then
                  push_bound keys bounds slot value result (before - st.fuel);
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
    (* The original transport and its eliminations bound every free
       variable in the projected function. Keep the body suspended. *)
    let value =
      match value with
      | Term.VField_transport _ -> value
      | _ -> engine.force st value
    in
    match value with
    | Term.VCall _ -> assert false
    | Term.VField_transport (_, spine) -> spine_bound bound spine
    | Term.VRigid (level, spine) ->
        spine_bound (Int.max bound (level + 1)) spine
    | Term.VFlex (_, spine) | Term.VDef (_, spine) | Term.VBlocked (_, spine, _)
      ->
        spine_bound bound spine
    | Term.VCon (_, fields) ->
        List.fold_left
          (fun bound field ->
            let field = Operands.force_operand st field in
            go bound field)
          bound fields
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
    | Term.VLevel (_, atoms) ->
        List.fold_left (fun bound (atom, _) -> go bound atom) bound atoms
  and captured bound binder closure =
    if
      live && binder.Term.tactic = None
      &&
      match binder.transport_levels with
      | Term.Open_levels _ -> false
      | _ -> true
    then slots bound (closure_slots closure.Term.body) closure.env
    else List.fold_left go_cell bound closure.env
  and go_cell bound cell = go bound (Operands.force_operand st cell)
  and slots bound mask env =
    match (mask, env) with
    | 0, _ | _, [] -> bound
    | -1, _ -> List.fold_left go_cell bound env
    | _, head :: tail ->
        let bound = if mask land 1 = 0 then bound else go_cell bound head in

        slots bound (mask lsr 1) tail
  and spine_bound bound spine =
    List.fold_left
      (fun bound -> function
        | Term.EApp value ->
            let value = Operands.force_operand st value in
            go bound value
        | Term.EProj _ -> bound)
      bound spine
  in
  go 0 value
