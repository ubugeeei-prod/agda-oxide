(* Roll back assignments, new metavariables, and delayed constraints unless
   a caller commits a successful run. [run] raises [Mismatch] for a definite
   failure. The work spent stays in the step budget. *)
type trial = Fits | Different | Waits

let trial ~commit st (run @ local) =
  (* A trial may run inside another; what an inner trial commits is undone
     with the outer one. *)
  let outer = st.Term.solution_trail in
  let count = st.meta_count and solved = st.solved in
  let postponed = st.postponed and depth = st.depth and origin = st.origin in
  let rollback () =
    List.iter
      (fun (meta, previous) -> st.metas.(meta).Term.solution <- previous)
      (Option.get st.solution_trail);
    if st.meta_count > count then
      Array.fill st.metas count (st.meta_count - count) (Term.dummy_meta ());
    st.meta_count <- count;
    st.solved <- solved;
    st.postponed <- postponed;
    st.depth <- depth;
    st.origin <- origin;
    st.solution_trail <- outer
  in
  st.solution_trail <- Some [];
  match run () with
  | () when st.postponed == postponed ->
      if commit then
        match outer with
        | None -> st.solution_trail <- None
        | Some earlier ->
            st.solution_trail <- Some (Option.get st.solution_trail @ earlier)
      else rollback ();
      Fits
  | () ->
      rollback ();
      Waits
  | exception Term.Mismatch ->
      rollback ();
      Different
  | exception error ->
      rollback ();
      raise error

(* Run [run] and keep what it does, unless it raises: then its
   assignments, new metavariables, and postponed equations are undone, as
   for a failed [trial]. *)
let undo_on_error st (run @ local) =
  let outer = st.Term.solution_trail in
  let count = st.meta_count and solved = st.solved in
  let postponed = st.postponed and depth = st.depth and origin = st.origin in
  st.solution_trail <- Some [];
  match run () with
  | result ->
      (match outer with
      | None -> st.solution_trail <- None
      | Some earlier ->
          st.solution_trail <- Some (Option.get st.solution_trail @ earlier));
      result
  | exception error ->
      List.iter
        (fun (meta, previous) -> st.metas.(meta).Term.solution <- previous)
        (Option.get st.solution_trail);
      if st.meta_count > count then
        Array.fill st.metas count (st.meta_count - count) (Term.dummy_meta ());
      st.meta_count <- count;
      st.solved <- solved;
      st.postponed <- postponed;
      st.depth <- depth;
      st.origin <- origin;
      st.solution_trail <- outer;
      raise error
