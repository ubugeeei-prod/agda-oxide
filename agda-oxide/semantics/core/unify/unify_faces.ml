module Branches = Unify_face_branches
module Restriction = Unify_face_restriction

let face_branch, projected_face, glue_field =
  Branches.(face_branch, projected_face, glue_field)

let restrict_face_operand = Restriction.restrict_face_operand

(* A constant arrow cannot return a function whose path domain mentions
   the arrow's fresh argument as an endpoint. Look only under a binder
   over an abstract type, where singleton eta cannot erase that endpoint. *)
let escaping_path_domain st (q : Term.postponed) =
  st.Term.faces.path >= 0 && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match (Eval.force st q.left, Eval.force st q.right) with
  | Term.VPi (a, x, left), Term.VPi (b, y, right)
    when a.visibility = Term.Explicit
         && b.visibility = Term.Explicit
         && not (a.irrelevant || b.irrelevant) -> (
      let z = Term.VRigid (q.level, []) in
      let body c = Eval.force st (Eval.instantiate st c z) in
      let endpoint arg =
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VRigid (i, []) -> i = q.level
        | _ -> false
      in
      let escapes domain path (result : Term.closure) =
        match (Eval.force st domain, Eval.force st path) with
        | Term.VRigid (_, []), Term.VDef (p, [ Term.EApp r; Term.EApp l; _; _ ])
          when p = st.faces.path && (endpoint l || endpoint r) ->
            not (Term.free_in 0 result.body)
        | _ -> false
      in
      match (body left, body right) with
      | Term.VPi (_, path, _), Term.VFlex _ -> escapes x path right
      | Term.VFlex _, Term.VPi (_, path, _) -> escapes y path left
      | _ -> false)
  | _ -> false

(* In a long conjunction, looking up every level in the original
   association list would scan the same assignments quadratically.
   Keep the first assignment, just like [List.assoc_opt]. *)
let face_environment names level map =
  if level >= 0 && level <= 65_536 && List.compare_length_with map 8 >= 0 then (
    let slots = Bytes.make level '\000' in
    List.iter
      (fun (i, b) ->
        if i >= 0 && i < level && Bytes.get slots i = '\000' then
          Bytes.set slots i (if b then '\002' else '\001'))
      map;
    List.init level (fun index ->
        let variable = level - 1 - index in
        {
          Term.operand_raw =
            (match Bytes.get slots variable with
            | '\002' -> Term.VDef (names.Term.one, [])
            | '\001' -> Term.VDef (names.zero, [])
            | _ -> Term.VRigid (variable, []));
        }))
  else
    List.init level (fun index ->
        let variable = level - 1 - index in
        {
          Term.operand_raw =
            (match List.assoc_opt variable map with
            | Some true -> Term.VDef (names.one, [])
            | Some false -> Term.VDef (names.zero, [])
            | None -> Term.VRigid (variable, []));
        })

(* [value] with the variables of [map] replaced by their endpoints. *)
let substitute st names level map value (quote @ local) =
  match map with
  | [] -> value
  | _ -> (
      let read value =
        let env = face_environment names level map in
        Eval.eval st env (quote value)
      in
      let expensive = Branches.expensive_face st in
      (* Only direct projection can start halfway through the warmup. *)
      let after_solve =
        st.scope.opening_at >= 0
        && st.scope.opening_at <> st.solved
        && st.fuel - 2048 <= st.scope.capture_after
      in
      if
        (not (expensive || after_solve))
        || st.operand_capture <> None || Eval.rewriting_active st
      then read value [@nontail]
      else
        match projected_face st names level map value with
        | This projected -> read projected [@nontail]
        | Null when not expensive -> read value [@nontail]
        | Null -> (
            let branch = face_branch st names level map value in
            match
              restrict_face_operand st ~nested:false names level map branch
            with
            | Some restricted -> restricted
            | None -> read branch [@nontail]))

(* Each Glue argument owns one open term for this comparison and level.
   Keep field selection and restriction ahead of reuse. A different
   branch needs its own readback. Every map supplies a fresh environment.
   A solve changes the count. A rollback can restore the count but changes
   the retraction epoch. One hit costs a tick, so skip cheaper reads. *)
let glue_operand st names level value @ local = exclave_
  let saved = stack_ { contents = None } in
  fun ~more map ->
    match glue_field st names level map value with
    | This result ->
        if not more then saved := None;
        result
    | Null ->
        let quote branch =
          if
            branch != value || st.operand_capture <> None
            || Eval.rewriting_active st
          then Eval.quote st level branch
          else
            match !saved with
            | Some (solved, epoch, term)
              when solved = st.solved && epoch = st.retractions ->
                Term.tick st;
                term
            | _ ->
                let before = st.fuel in
                let term = Eval.quote st level value in
                if more && before - st.fuel > 1 then
                  saved := Some (st.solved, st.retractions, term);
                term
        in
        let v = substitute st names level map value quote in
        if not more then saved := None;
        Eval.apply st v (Term.VDef (Term.erased, []))

(* Read [value] in the environment of a map. Share the full readback across
   [multiple] sibling maps, still evaluating it separately in each
   environment. Between maps a successful solve increments [solved]. A
   failed trial restores both solutions and count. *)
let face_reader st names level ~multiple value =
  let saved = ref None in
  let whole () =
    match !saved with
    | Some (solved, body) when st.Term.solved = solved -> body
    | _ ->
        let body = Eval.quote_faces st level value in
        saved := Some (st.solved, body);
        body
  in
  fun map env ->
    if map = [] then value
    else if st.Term.operand_capture <> None || Eval.rewriting_active st then
      Eval.eval st env (Eval.quote st level value)
    else
      let branch = face_branch st names level map value in
      match
        (* A retained path can already dominate this comparison's
           readback cost before the first expensive reduction. *)
        if
          branch != value || Branches.expensive_face st
          || st.retain_calls
             && st.scope.retained_at = st.retractions
             && Array.length st.scope.retained > 0
        then restrict_face_operand st ~nested:true names level map branch
        else None
      with
      | Some restricted -> restricted
      | None ->
          let body =
            if (not multiple) || branch != value then Eval.quote st level branch
            else whole ()
          in
          Eval.eval st env body

(* Compare two partial elements on each face of [maps]. Neither quotation
   nor its guard escapes this comparison. *)
let compare_faces st names level maps left right (compare @ local) =
  let multiple = match maps with _ :: _ :: _ -> true | _ -> false in
  let left = face_reader st names level ~multiple left
  and right = face_reader st names level ~multiple right in
  let proof = Term.VDef (Term.erased, []) in
  let rec each = function
    | [] -> ()
    | map :: rest ->
        let env = if map = [] then [] else face_environment names level map in
        compare map
          (Eval.apply st (left map env) proof)
          (Eval.apply st (right map env) proof);
        each rest
  in
  each maps [@nontail]

(* Check the entire rigid substitution before comparing quoted syntax.
   For nested projections, retry with both bodies read at the same fresh
   point. Both attempts share one syntax table and step budget. *)
let same_transport_line st level ~nested (l : Term.closure) (r : Term.closure) =
  let rec env l r =
    match (l, r) with
    | ( { Term.operand_raw = Term.VRigid (x, []) } :: xs,
        { Term.operand_raw = Term.VRigid (y, []) } :: ys )
      when x = y ->
        Term.tick st;
        env xs ys
    | [], [] -> true
    | _ -> false
  in
  let depth = min 256 (st.max_depth - st.depth) in
  Unify_bodies.with_comparison st ~depth ~budget:8_388_608 (fun same ->
      if
        env
          (Eval.observed_fields st l.Term.env)
          (Eval.observed_fields st r.Term.env)
        && same l.body r.body
      then true
      else if nested then
        let quote c =
          Eval.quote_line st (level + 1)
            (Eval.instantiate st c (Term.VRigid (level, [])))
        in
        same (quote l) (quote r)
      else false)

(* Path eta inserts an ordinary application on one side of the
   comparison. A sealed path stays blocked in both representations.
   Check the declared family and both endpoints without opening it. *)
let sealed_path_eta (engine : Unify_spines.engine) (mode @ local) st level line
    fn spine blocker =
  match (line, spine) with
  | ( Term.EApp i :: Term.EApp path :: ([ _; _; _; _ ] as faces),
      Term.EApp j :: prefix )
    when blocker = Term.undefined fn
         && Unify_rigid_support.sealed_blocker st fn blocker -> (
      match
        ( Unify_path_lines.force_path_operand st i,
          Unify_path_lines.force_path_operand st j,
          Unify_path_lines.force_path_operand st path )
      with
      | ( Term.VRigid (x, []),
          Term.VRigid (y, []),
          Term.VBlocked (head, args, reason) )
        when x = level - 1 && y = x && head = fn && reason = blocker -> (
          let boundary () =
            match Unify_spines.applied_type st (Term.global st fn) prefix with
            | Term.VDef (p, actual) when p = st.faces.path -> actual
            | _ -> raise Term.Mismatch
          in
          if engine.same_spine st level args prefix then
            match boundary () with
            | actual -> engine.same_spine st level actual faces
            | exception Term.Mismatch -> false
          else
            (* Level joins can still wait on the enclosing application.
               Keep their equations with the solutions, or undo both if
               the inferred arguments violate the declared boundary. *)
            Unify_spines.can_solve mode
            && st.operand_capture = None
            && (not (Eval.rewriting_active st))
            &&
            try
              Unify_trials.undo_on_error st (fun () ->
                  engine.unify_stuck_spines st Unify_spines.Solve level fn args
                    prefix;
                  engine.unify_spine st Unify_spines.Solve level (boundary ())
                    faces;
                  true)
            with Term.Mismatch -> false)
      | _ -> false)
  | _ -> false
