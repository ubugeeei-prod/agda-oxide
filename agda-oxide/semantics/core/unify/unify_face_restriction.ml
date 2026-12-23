(* The value cannot be restricted within these rules or the step limit. *)
exception Full

let hidden st id =
  id < 0 || id >= st.Term.global_count || st.globals.(id).Term.sealed

(* [value], an application of [id], at the changed arguments [spine]. *)
let replay st ~nested value id spine =
  if hidden st id then raise Full
  else
    match (st.Term.globals.(id).Term.definition, value) with
    | (Term.Axiom | Term.Datatype _), Term.VDef _ -> Term.VDef (id, spine)
    | ( Term.Primitive
          ( Term.Interval_negation _ | Term.Interval_min | Term.Interval_max
          | Term.Partial_union _ | Term.Path_apply
          | Term.Kan (Term.Transport, _) ),
        _ ) ->
        Eval.reapply st id spine
    (* An unapplied wall can capture the restricted variable in
       an argument. Replay the changed spine, then reduce its
       enclosing composition with the new extent. *)
    | ( ( Term.Function _
        | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) ),
        Term.VDef _ )
      when nested ->
        Eval.reapply st id spine
    | _ -> raise Full

(* Substitute one interval level in a checked wall. Carry the substitution
   through environments and neutral arguments without opening binders. Only
   recompute a changed head when we know how to replay its eliminations.
   The memo is private to this endpoint and compares physical nodes.
   Keep the direct-slot restriction for standalone substitution. Later
   conversions there rely on sharing established by the full readback. *)
let restrict st ~nested names variable point value =
  let start = st.Term.fuel in
  let step () =
    if start - st.fuel >= 32_768 then raise Full;
    Term.tick st
  in
  let endpoint =
    Term.VDef ((if point then names.Term.one else names.zero), [])
  in
  let seen = ref [||] in
  let rec visit depth v =
    if depth <= 0 then raise Full;
    step ();
    match v with
    | Term.VRigid (k, []) ->
        if k <> variable then v else if nested then endpoint else raise Full
    | Term.VRigid (k, _) when k = variable -> raise Full
    | Term.VDef (_, []) | Term.VFlex (_, []) | Term.VLit _ | Term.VLevel (_, [])
      ->
        v
    | _ when start - st.fuel < 64 -> node (depth - 1) v
    | _ -> (
        if Array.length !seen = 0 then seen := Array.make 512 [];
        let i = Hashtbl.hash_param 64 64 v land 511 in
        match List.assq_opt v !seen.(i) with
        | Some y -> y
        | None ->
            let before = st.fuel in
            let y = node (depth - 1) v in
            let bucket = !seen.(i) in
            if before - st.fuel >= 4 && List.length bucket < 8 then
              !seen.(i) <- (v, y) :: bucket;
            y)
  and node depth v =
    match v with
    | Term.VLam (b, c) ->
        let env = cells depth c.Term.env in
        if env == c.env then v else Term.VLam (b, { c with Term.env })
    | Term.VPi (b, a, c) ->
        let dom = visit depth a in
        let env = cells depth c.Term.env in
        if dom == a && env == c.env then v
        else Term.VPi (b, dom, { c with Term.env })
    | Term.VCon (i, xs) ->
        let ys = cells depth xs in
        if ys == xs then v else Term.VCon (i, ys)
    | Term.VRigid (i, xs) ->
        let ys = spine depth xs in
        if ys == xs then v else Term.VRigid (i, ys)
    | Term.VFlex (i, xs) ->
        let ys = spine depth xs in
        if ys == xs then v else Term.VFlex (i, ys)
    | Term.VDef (i, xs)
    | Term.VBlocked (i, xs, _)
    | Term.VField_transport (i, xs) ->
        let ys = spine depth xs in
        if ys == xs then v else replay st ~nested v i ys
    | Term.VSort (Term.VUniverse a | Term.VStrict a | Term.VProposition a) ->
        if visit depth a == a then v else raise Full
    | Term.VLevel (_, xs) ->
        List.iter (fun (a, _) -> if visit depth a != a then raise Full) xs;
        v
    | Term.VSort _ | Term.VLit _ -> v
    | Term.VCall (i, xs, _) when nested ->
        (* Only the supplied arguments of a closed definition can
           depend on this point. Never reuse a changed image. *)
        let ys = spine depth xs in
        if ys == xs then v
        else if hidden st i then raise Full
        else Eval.reapply st i ys
    | Term.VCall _ | Term.VPending _ -> raise Full
  and cells ?(direct = false) depth = function
    | [] -> []
    | (x as cell) :: xs as all ->
        let x = Eval.force_operand st x in
        let y =
          match x with
          | Term.VRigid (i, []) when direct && i = variable ->
              step ();
              endpoint
          | _ -> visit depth x
        in
        let ys = cells ~direct (depth - 1) xs in
        if y == x && ys == xs then all
        else (if y == x then cell else { Term.operand_raw = y }) :: ys
  and spine depth = function
    | [] -> []
    | e :: xs as all ->
        if depth <= 0 then raise Full;
        let r =
          match e with
          | Term.EApp x ->
              let x = Eval.force_operand st x in
              let y = visit depth x in
              if x == y then e else Term.EApp { Term.operand_raw = y }
          | Term.EProj _ ->
              step ();
              e
        in
        let ys = spine (depth - 1) xs in
        if r == e && ys == xs then all else r :: ys
  in
  let depth = min 256 (st.max_depth - st.depth) in
  try
    match value with
    | Term.VLam (b, c) ->
        let env = cells ~direct:true depth c.Term.env in
        Some
          (if env == c.env then value else Term.VLam (b, { c with Term.env }))
    | _ -> Some (visit depth value)
  with Full -> None

(* [value] at the endpoint that a map of one variable assigns, when only
   closed captures or a partial union have to be visited. *)
let restrict_face_operand st ~nested names level map value =
  let eligible = function
    | Term.VLam (_, c) -> List.compare_length_with c.Term.env 48 <= 0
    | Term.VDef (id, _) when nested && id >= 0 && id < st.Term.global_count ->
        st.globals.(id).Term.definition
        = Term.Primitive (Term.Partial_union names)
    | _ -> false
  in
  match map with
  | [ (variable, point) ]
    when variable >= 0 && variable < level
         && st.call_inference = Term.Unique
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && eligible value ->
      restrict st ~nested names variable point value
  | _ -> None
