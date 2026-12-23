module LevelTrials = Metas_level_trials

(* The body of an inferred family can live in Set (i ⊔ j ⊔ m) when
   its result must live in Set m. An earlier equation may already bound
   the same maximum by i ⊔ j. Only combine that equation with evidence
   from checking a solution. Keep ordinary level comparisons unchanged. *)
let infer core level inferred expected =
  let split = function
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ]) -> (
        match (a, b, c) with
        | (Term.VFlex _ as m), Term.VRigid (x, []), Term.VRigid (y, [])
        | Term.VRigid (x, []), (Term.VFlex _ as m), Term.VRigid (y, [])
        | Term.VRigid (x, []), Term.VRigid (y, []), (Term.VFlex _ as m) ->
            Some (m, x, y)
        | _ -> None)
    | _ -> None
  in
  match (split (Eval.force core inferred), Eval.force core expected) with
  | Some (m, x, y), (Term.VFlex (id, args) as target) when x <> y ->
      let rec slots limit a b = function
        | [] -> a && b
        | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
          when i >= 0 && i < limit ->
            Term.tick core;
            slots i (a || x = i) (b || y = i) rest
        | _ -> false
      in
      let same = function
        | Term.VFlex (n, spine) when id = n ->
            LevelTrials.same_variables core args spine
        | _ -> false
      in
      let pair a b = (a = x && b = y) || (a = y && b = x) in
      let upper total = function
        | Term.VLevel (0, [ (Term.VRigid (a, []), 0); (Term.VRigid (b, []), 0) ])
          when pair a b -> (
            match split total with
            | Some (n, i, j) -> pair i j && same n
            | _ -> false)
        | _ -> false
      in
      let rec search fuel = function
        | [] -> false
        | _ when fuel = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            ((not q.guarded) && (upper q.left q.right || upper q.right q.left))
            || search (fuel - 1) rest
      in
      if slots level false false args && same m && search 32 core.postponed then
        ignore
          (Unify.try_equate core level target
             (Term.VLevel
                (0, [ (Term.VRigid (x, []), 0); (Term.VRigid (y, []), 0) ])))
  | _ -> ()

(* Once a declaration can learn nothing more from its arguments,
   lossy inference may try matching the operands of two small joins.
   A join is not injective. Keep only a fresh assignment that makes the
   entire equation convertible and leave every constraint for retry. *)
let try_argument st mark also (q : Term.postponed) =
  let rec align slot xs ys =
    match (xs, ys) with
    | [], [] -> slot
    | (Term.VRigid (i, []), 0) :: xs, (Term.VRigid (j, []), 0) :: ys when i = j
      ->
        align slot xs ys
    | ( ((Term.VFlex (m, _) as hole), 0) :: xs,
        ((Term.VRigid (_, []) as rigid), 0) :: ys )
    | ( ((Term.VRigid (_, []) as rigid), 0) :: xs,
        ((Term.VFlex (m, _) as hole), 0) :: ys )
      when Option.is_none slot
           && (let birth = Term.meta_birth st m in
               birth >= mark
               || List.exists
                    (fun (first, limit) ->
                      Term.tick st;
                      first <= birth && birth < limit)
                    also)
           && not (Term.meta_frozen st m || Term.meta_solved st m) ->
        align (Some (m, hole, rigid)) xs ys
    | _ -> None
  in
  match (q.left, q.right) with
  | Term.VLevel (0, xs), Term.VLevel (0, ys)
    when st.call_inference = Term.Lossy
         && st.faces.path < 0 && q.arguments > 0 && (not q.guarded)
         && List.compare_length_with xs 3 <= 0 -> (
      match align None xs ys with
      | Some (m, hole, rigid) ->
          Unify.trial ~commit:true st (fun () ->
              Unify.resume st q (fun () ->
                  Unify.equate st q.level hole rigid;
                  if
                    not
                      (Term.meta_solved st m
                      && Unify.convertible st q.level q.left q.right)
                  then raise Term.Mismatch))
          = Unify.Fits
      | None -> false)
  | _ -> false

let sealed_arguments st mark =
  let rec search fuel = function
    | [] -> ()
    | _ when fuel = 0 -> ()
    | q :: rest ->
        Term.tick st;
        ignore (try_argument st mark [] q);
        search (fuel - 1) rest
  in
  if
    st.Term.postponed <> []
    && st.call_inference = Term.Lossy
    && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then search 64 st.postponed

let try_sections ~also ~complete core first eq =
  (complete
  || core.Term.call_inference = Term.Lossy
  || core.call_inference = Term.Unique)
  && Metas_applied_sections.solve ~complete core first eq
  || (core.call_inference = Term.Unique || core.call_inference = Term.Lossy)
     && Metas_nested_sections.solve core first eq
  || try_argument core first also eq
  || Metas_section_levels.solve ~early:false core first eq
