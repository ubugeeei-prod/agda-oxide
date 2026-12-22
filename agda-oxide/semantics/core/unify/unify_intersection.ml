module Metavariables = Unify_metavariables

(* In [?f Γ r = ?f Γ (record fields)] or [?f Γ i = ?f Γ i0], the
   variable is arbitrary. When the other argument and shared
   prefix cannot depend on it, the solution must ignore that slot.
   An endpoint equation may arrive under extra Pi binders. In that
   case require every shared input to precede the interval.
   Equal values at i0 and i1 alone give no such constraint. *)
let independent st level meta left right =
  let rec shared slot (xs @ local) (ys @ local) =
    match (xs, ys) with
    | [], [] -> true
    | x :: xs, y :: ys ->
        Term.tick st;
        x = y && (slot = level - 1 || (x >= 0 && x < slot)) && shared slot xs ys
    | _ -> false
  in
  let independent_input slot = function
    | Term.VCon (id, fields) when slot = level - 1 ->
        let info = Term.constructor_info st id in
        Term.eta_record st info.datatype
        && List.compare_length_with fields info.fields = 0
    | Term.VDef (id, []) when id >= 0 ->
        let ends = st.faces.endpoints in
        (id = ends.zero || id = ends.one)
        && st.operand_capture = None
        && not (Eval.rewriting_active st)
    | _ -> false
  in
  match (left, right) with
  | Term.EApp x :: xs, Term.EApp y :: ys -> (
      match
        ( Eval.force st (Eval.force_operand st x),
          Eval.force st (Eval.force_operand st y) )
      with
      | Term.VRigid (slot, []), value
        when slot >= 0 && slot < level && independent_input slot value -> (
          match
            ( Metavariables.argument_heads st [] 0 true xs,
              Metavariables.argument_heads st [] 0 true ys )
          with
          | ( Metavariables.Variables (arity, a, true),
              Metavariables.Variables (_, b, true) )
            when shared slot a b
                 && (not (Metavariables.contains st slot a))
                 && not
                      (Metavariables.contains st slot
                         (Rename.free_variables level
                            (Eval.quote st level value))) ->
              let solved = st.solved in
              let rec keep n = exclave_
                if n = 0 then [ false ] else true :: keep (n - 1)
              in
              Metavariables.narrow st meta (arity + 1) (keep arity) (fun x -> x);
              solved <> st.solved
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In [?f Γ x y = ?f Γ y y], the fresh x can vary independently
   of y. Require the whole prefix to be identical and linear, and
   check the repeated side for projections as well as applications. *)
let diagonal st level (linear @ local) (repeated @ local) spine =
  let rec agrees (xs @ local) (ys @ local) =
    match (xs, ys) with
    | [ x; y ], [ a; b ] -> x = level - 2 && y = level - 1 && a = y && b = y
    | x :: xs, y :: ys -> x = y && x >= 0 && x < level - 2 && agrees xs ys
    | _ -> false
  in
  let bare = function
    | Term.EApp arg -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VRigid (_, []) -> true
        | _ -> false)
    | Term.EProj _ -> false
  in
  level >= 2
  && st.Term.operand_capture = None
  && (not (Eval.rewriting_active st))
  && agrees linear repeated && List.for_all bare spine

(* For [?f x y = ?f x z], a solution can only use the common slots.
   Require two linear spines or a linear spine and its diagonal. *)
let intersect st level meta left right =
  let rec common (xs @ local) (ys @ local) @ local =
    match (xs, ys) with
    | x :: xs, y :: ys ->
        Term.tick st;
        exclave_ (x = y) :: common xs ys
    | _ -> []
  in
  if st.Term.metas.(meta).Term.kept || st.metas.(meta).Term.frozen then false
  else
    match
      ( Metavariables.argument_heads st [] 0 true left,
        Metavariables.argument_heads st [] 0 true right )
    with
    | ( Metavariables.Variables (arity, xs, left_linear),
        Metavariables.Variables (other, ys, right_linear) )
      when arity = other
           && ((left_linear && right_linear)
              || (left_linear && diagonal st level xs ys right)
              || (right_linear && diagonal st level ys xs left)) ->
        let solved = st.solved in
        Metavariables.narrow st meta arity (common xs ys) (fun keep -> keep);
        st.solved <> solved
    | _ ->
        independent st level meta left right
        || independent st level meta right left
