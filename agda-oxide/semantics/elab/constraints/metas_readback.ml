(* Generalizable variables kept by the session do not delay an obligation. *)
let not_kept e id = not (Session.Ids.mem e.Session.session.kept_types id)

(* A solved value may still contain unsolved metas. *)
let solution_has_meta e level solution =
  if e.Session.core.operand_capture = None && not (Eval.rewriting_active e.core)
  then Eval.readback_has_meta e.core level (not_kept e) solution
  else Session.term_has_meta e (Eval.quote e.core level solution)

(* Whether one of the first fields is local to the group being checked, or
   a constructed value. Inspect retained calls without forcing their
   inferred arguments. *)
let local_field (core : Term.t) fields =
  let is_function id =
    id >= 0
    &&
    match (Term.global core id).definition with
    | Term.Function _ -> true
    | _ -> false
  in
  let rec scan left = function
    | _ when left = 0 -> false
    | [] -> false
    | { Term.operand_raw = Term.VLam _ | Term.VCon (_, _ :: _) } :: _ -> true
    | {
        Term.operand_raw =
          Term.VCall
            ( _,
              Term.EApp
                { Term.operand_raw = Term.VRigid (_, []) | Term.VFlex _ }
              :: _,
              Term.VCon (_, _ :: _) );
      }
      :: _ ->
        true
    | { Term.operand_raw = Term.VCall (_, _, Term.VDef (head, _)) } :: _
      when is_function head ->
        true
    | { Term.operand_raw = Term.VCall (id, _, _) } :: _
      when id >= core.scope.completed_globals ->
        true
    | _ :: rest -> scan (left - 1) rest
  in
  scan 16 fields

(* Whether a bounded probe is enough. In an ordinary opaque block, finish
   the scan while the definitions named by its unfolding clause are still
   visible. *)
let bounded_solution (core : Term.t) ~block = function
  | Term.VCon (_, fields) when core.call_inference = Term.Lossy ->
      if core.faces.path < 0 then block < 0 else local_field core fields
  | Term.VCon (_, [ _; _ ]) as solution ->
      core.call_inference = Term.Unique
      && core.faces.path < 0 && block < 0 && core.retain_calls
      && (not core.scope.reading_line)
      && (not core.scope.reading_endpoint)
      && Metas_dependencies.bounded_map solution
  | _ -> false

(* A probe that reaches the limit keeps the parent for another pass. *)
let probe_readback core pending level solution =
  let query = Eval.Readback.Pending pending in
  let remaining = ref 1024 in
  let rec visit level value =
    if !remaining = 0 then true
    else (
      decr remaining;
      if !remaining land 63 = 0 then Term.tick core;
      Eval.readback_occurs core query visit level value)
  in
  visit level solution

let retry_readback (core : Term.t) ~block pending level solution =
  if bounded_solution core ~block solution then
    probe_readback core pending level solution
  else if Metas_dependencies.distinct_blocked core ~block solution then
    Metas_dependencies.blocked_readback core pending level solution
  else Eval.readback_has_meta core level pending solution

let retry_solution e level solution =
  let core = e.Session.core in
  if core.operand_capture <> None || Eval.rewriting_active core then
    solution_has_meta e level solution
  else
    let pending = not_kept e and block = e.unfolding.block in
    (not (Metas_dependencies.closed_record core ~block pending solution))
    && retry_readback core ~block pending level solution

(* Whether every meta of the store is solved, so that no solution can wait
   for one. Store witnesses expire on extension or retraction during this
   settlement. With paths, scan the store again only after enough steps to
   pay for it. In an ordinary file the completed groups are already settled,
   so inspect the newer metas once for each change of the store. Reading a
   solution instead can expand a proof far larger than the store. *)
let[@inline always] closed_store (core : Term.t) kept =
  let last_scan = ref core.fuel and ordinary = core.faces.path < 0 in
  let closed_count = ref (-1) and closed_epoch = ref (-1) in
  let settled_count = ref (-1) and settled_at = ref (-1) in
  let settled_epoch = ref (-1) and settled = ref false in
  let settled_file ~block count =
    Metas_dependencies.plain_file core ~block
    &&
    let solved = Term.solved_count core in
    if
      !settled_count <> count || !settled_at <> solved
      || !settled_epoch <> core.retractions
    then (
      settled := Metas_closed.settled_store core (fun id -> not (kept id));
      settled_count := count;
      settled_at := solved;
      settled_epoch := core.retractions);
    !settled
  in
  fun ~block solution ->
    let count = Term.meta_count core in
    if ordinary <> (core.faces.path < 0) then false
    else if ordinary && settled_file ~block count then true
    else if ordinary && not (Metas_dependencies.costly_map core ~block solution)
    then false
    else if !closed_count = count && !closed_epoch = core.retractions then true
    else if
      (not ordinary) && !last_scan - Term.remaining_steps core < max 65536 count
    then false
    else
      let rec scan id =
        if id < 0 then true
        else (
          if id land 63 = 0 then Term.tick core;
          (Term.meta_solved core id || ((not ordinary) && kept id))
          && scan (id - 1))
      in
      let closed = scan (count - 1) in
      last_scan := Term.remaining_steps core;
      if closed then (
        closed_count := count;
        closed_epoch := core.retractions);
      closed

(* Lossy inference in a file without paths, sized types or cumulativity. *)
let ordinary_retries (e : Session.state) =
  e.core.faces.path < 0
  && e.core.call_inference = Term.Lossy
  && not (Options.sized_types e.options || Options.cumulativity e.options)

let settled_pair (e : Session.state) (obligation : Session.obligation) solution
    =
  let block = e.unfolding.block in
  let closed =
    if ordinary_retries e then Metas_dependencies.closed_pair
    else Metas_dependencies.closed_map
  in
  closed e.core ~block (not_kept e) obligation.obligation_meta solution
