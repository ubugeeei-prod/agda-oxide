(* Encode a bounded sequence of nonzero indices. Overflow disables reuse. *)
let field_path path index =
  if path = 0 || path > max_int lsr 6 || index >= 63 then 0
  else (path lsl 6) lor (index + 1)

(* A pair of proofs can outlive a single settlement. When the field's
   type is a call returning a function, opening a lambda to compare it
   again can repeat the whole proof. Further assignments preserve a
   completed equality. Keep the witness on the parent, never on a
   newly adopted field. Adding a helper in this group preserves the
   equation. Completing the group advances the prefix, and withholding
   a definition advances the retraction count. *)
let check_costly_field ~minimum (st : Term.t) check obligation path value
    expected =
  if path <= 0 || not (Metas_dependencies.plain_store st) then
    ignore (check obligation value expected)
  else
    let epoch = st.retractions and scope = st.scope in
    let completed =
      match obligation.Session.obligation_field with
      | This (generation, stamp, globals, depth, completed)
        when stamp = epoch && depth = st.depth
             && generation = scope.generation
             && globals = scope.completed_globals ->
          completed
      | _ -> 0
    in
    (* Field paths are positive and use six bits per child. A negative
       parent denotes completed checks of exactly its first two children.
       Neither child can evict the other on the next traversal. *)
    let pair = match path land 63 with 1 | 2 -> -(path lsr 6) | _ -> 0 in
    if completed = path || (pair < 0 && completed = pair) then Term.tick st
    else
      let before = st.fuel
      and reads = scope.argument_reads
      and depth = st.depth in
      let solved = st.solved
      and metas = st.meta_count
      and pending = st.postponed in
      if
        check obligation value expected
        && before - st.fuel >= minimum
        && depth = st.depth && epoch = st.retractions && pending == st.postponed
        && reads = scope.argument_reads
        && solved = st.solved && metas = st.meta_count
      then
        let sibling = path lxor 3 in
        let completed =
          if pair < 0 && completed = sibling then pair else path
        in
        obligation.obligation_field <-
          This
            (scope.generation, epoch, scope.completed_globals, depth, completed)

let check_field st check obligation path value expected =
  match expected with
  | Term.VCall (_, _, Term.VPi _) ->
      check_costly_field ~minimum:65536 st check obligation path value expected
  | _ -> ignore (check obligation value expected)

(* A rigid field can reappear each time an unrelated hole is solved.
   Its type comparison belongs to this exact field of this parent.
   Keep checking flexible blockers and incomplete definitions afresh. *)
let check_rigid_field (st : Term.t) check obligation path value expected =
  match (value, expected) with
  | Term.VBlocked (id, _ :: _, blocker), Term.VDef _
    when blocker = Term.rigid && id >= 0
         && id < st.scope.completed_globals
         && st.scope.flexible_scrutinee = Null
         && st.faces.path < 0
         && st.call_inference = Term.Unique ->
      check_costly_field ~minimum:8192 st check obligation path value expected
  | _ -> ignore (check obligation value expected)

(* A parent record can return while a different field is still pending.
   Reuse an expensive completed comparison only at the very same field
   of the same obligation in this settlement. Assigning more metas
   preserves the equation. Retraction invalidates the witness. *)
let check_function_field (st : Term.t) check =
  let recent = ref [] in
  let next = ref 0 in
  fun obligation path value expected ->
    let eligible =
      path > 0 && st.faces.path >= 0
      && st.call_inference = Term.Lossy
      && st.operand_capture = None
      && (not (Eval.rewriting_active st))
      && match expected with Term.VPi _ -> true | _ -> false
    in
    let epoch = st.retractions in
    if
      eligible
      && List.exists
           (fun (who, key, stamp) ->
             who == obligation && key = path && stamp = epoch)
           !recent
    then Term.tick st
    else
      let before = st.fuel and solved = st.solved and pending = st.postponed in
      if
        check obligation value expected
        && eligible
        && before - st.fuel >= 16384
        && solved = st.solved && pending == st.postponed
        && epoch = st.retractions
      then (
        if !next = 16 then (
          recent := [];
          next := 0);
        incr next;
        recent := (obligation, path, epoch) :: !recent)
