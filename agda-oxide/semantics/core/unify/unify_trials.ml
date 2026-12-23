(* Roll back assignments, new metavariables, and delayed constraints unless
   a caller commits a successful run. [run] raises [Mismatch] for a definite
   failure. The work spent stays in the step budget. *)
type trial = Fits | Different | Waits

(* Record every semantic observation of argument depth, including one
   made by a failed branch. Saving, restoring and incrementing the counter
   on entry to an argument do not inspect its absolute value. *)
let[@inline] observed_arguments st =
  let scope = st.Term.scope in
  scope.argument_reads <- scope.argument_reads + 1;
  st.argument_depth

(* A later carrier can determine both unknowns in its universe join. *)
let joined_levels left right =
  let open_pair = function
    | Term.VLevel (0, [ (Term.VFlex _, 0); (Term.VFlex _, 0) ]) -> true
    | _ -> false
  in
  open_pair left || open_pair right

(* A later argument can determine the whole record after a nested
   application asked for a projection. Only cross one extra argument
   boundary, and keep the same binder and inversion context. *)
let retryable st level before =
  match st.Term.postponed with
  | q :: tail
    when tail == before
         && st.call_inference = Term.Lossy
         && (not q.Term.guarded) && q.level = level
         && q.inversion = st.inversion_depth -> (
      match (q.arguments - observed_arguments st, q.left, q.right) with
      | 1, Term.VFlex _, _
      | 1, _, Term.VFlex _
      | 2, Term.VFlex (_, Term.EProj _ :: _), _
      | 2, _, Term.VFlex (_, Term.EProj _ :: _) ->
          true
      | 1, _, _ -> joined_levels q.left q.right
      | _ -> false)
  | _ -> false

(* The argument comparison re-enters the final argument itself. *)
let retry st (q : Term.postponed) (run @ local) =
  let depth = st.Term.argument_depth in
  st.argument_depth <- q.arguments - 1;
  match run () with
  | () -> st.argument_depth <- depth
  | exception error ->
      st.argument_depth <- depth;
      raise error

(* A dependent argument can carry both endpoint types before it carries
   their line. Wait for that line only when these are the two direct
   equations for the same flexible head at opposite endpoints. *)
let paired_endpoints st level before =
  let endpoint (q : Term.postponed) =
    if
      (not q.guarded) && q.level = level
      && q.inversion = st.Term.inversion_depth
      && q.arguments = observed_arguments st + 1
    then
      match (q.left, q.right) with
      | ( Term.VFlex
            (m, Term.EApp { operand_raw = Term.VDef (point, []); _ } :: _),
          _ )
      | ( _,
          Term.VFlex
            (m, Term.EApp { operand_raw = Term.VDef (point, []); _ } :: _) ) ->
          #(m, point)
      | _ -> #(-1, -1)
    else #(-1, -1)
  in
  match st.postponed with
  | later :: first :: saved
    when saved == before && st.call_inference = Term.Lossy ->
      let #(a, i) = endpoint first and #(b, j) = endpoint later in
      let ends = st.faces.endpoints in
      a >= 0 && a = b && i >= 0 && j >= 0
      && ((i = ends.zero && j = ends.one) || (i = ends.one && j = ends.zero))
  | _ -> false

let unrecoverable st level before =
  st.Term.postponed != before
  && not (retryable st level before || paired_endpoints st level before)

(* The state that a trial starts from. A trial may run inside another; what
   an inner trial commits is undone with the outer one, whose solutions so
   far are in [outer]. *)
module Start = struct
  type t = #{
    outer : (int * Term.value option) list option;
    count : int;
    solved : int;
    postponed : Term.postponed list;
    depth : int;
    origin : int;
  }

  let mark st =
    let start =
      #{
         outer = st.Term.solution_trail;
         count = st.meta_count;
         solved = st.solved;
         postponed = st.postponed;
         depth = st.depth;
         origin = st.origin;
       }
    in
    st.solution_trail <- Some [];
    start

  let commit st start =
    match start.#outer with
    | None -> st.Term.solution_trail <- None
    | Some earlier ->
        st.solution_trail <- Some (Option.get st.solution_trail @ earlier)

  let roll_back st start =
    Term.retract st (Option.get st.Term.solution_trail) ~count:start.#count;
    st.solved <- start.#solved;
    st.postponed <- start.#postponed;
    st.depth <- start.#depth;
    st.origin <- start.#origin;
    st.solution_trail <- start.#outer
end

let trial ~commit st (run @ local) =
  let start = Start.mark st in
  match run () with
  | () when st.postponed == start.#Start.postponed ->
      if commit then Start.commit st start else Start.roll_back st start;
      Fits
  | () ->
      Start.roll_back st start;
      Waits
  | exception Term.Mismatch ->
      Start.roll_back st start;
      Different
  | exception error ->
      Start.roll_back st start;
      raise error

(* Run [run] and keep what it does, unless it raises: then its
   assignments, new metavariables, and postponed equations are undone, as
   for a failed [trial]. *)
let undo_on_error st (run @ local) =
  let start = Start.mark st in
  match run () with
  | result ->
      Start.commit st start;
      result
  | exception error ->
      Start.roll_back st start;
      raise error
