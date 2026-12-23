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
    (* Each path ends in a six-bit child index. In a negative witness
       the same six bits of the magnitude are a mask for the first six
       children. Higher indices retain a single positive path. *)
    let index = path land 63 and parent = path land lnot 63 in
    let bit = if index > 0 && index <= 6 then 1 lsl (index - 1) else 0 in
    let mask =
      if completed < 0 && -completed land lnot 63 = parent then
        -completed land 63
      else 0
    in
    if completed = path || mask land bit <> 0 then Term.tick st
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
        let completed = if bit = 0 then path else -(parent lor mask lor bit) in
        obligation.obligation_field <-
          This
            (scope.generation, epoch, scope.completed_globals, depth, completed)

let check_field st check obligation path value expected =
  match expected with
  | Term.VCall (_, _, Term.VPi _) ->
      check_costly_field ~minimum:65536 st check obligation path value expected
  | _ -> ignore (check obligation value expected)

(* An ordinary record can expose several consecutive proof functions
   directly, even when no call wraps their Pi types. *)
let check_ordinary_field st check obligation path value expected =
  match (value, expected) with
  | Term.VLam _, Term.VPi _ when path land 63 <= 6 ->
      check_costly_field ~minimum:65536 st check obligation path value expected
  | _ -> check_field st check obligation path value expected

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
