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

(* A saturated path application or partial union can select its result
   before readback when the map directly fixes its deciding variable.
   In particular a right face alone cannot override a true left face. *)
let face_branch st names level map value =
  let endpoint id expected =
    id >= 0 && id < st.Term.global_count
    && Eval.interval_endpoint st (Term.VDef (id, [])) = Some expected
  in
  let select variable zero one =
    if variable < 0 || variable >= level then value
    else
      match List.assoc_opt variable map with
      | Some true when endpoint names.Term.one Term.Interval_one ->
          Term.tick st;
          one
      | Some false when endpoint names.zero Term.Interval_zero ->
          Term.tick st;
          zero
      | _ -> value
  in
  match value with
  | Term.VDef (id, spine) when id >= 0 && id < st.global_count -> (
      match (st.globals.(id).Term.definition, Eval.observed_spine st spine) with
      | ( Term.Primitive Term.Path_apply,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (variable, []) };
            Term.EApp _;
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
          ] ) ->
          let right = Eval.force_operand st right in
          let left = Eval.force_operand st left in
          select variable left right
      | ( Term.Primitive (Term.Partial_union _),
          [
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VRigid (variable, []) };
            Term.EApp _;
          ] ) ->
          let right = Eval.force_operand st right in
          let left = Eval.force_operand st left in
          select variable right left
      | ( Term.Primitive (Term.Partial_union _),
          [
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VDef (neg, negated) };
            Term.EApp _;
          ] )
        when neg >= 0 && neg < st.global_count
             &&
             match st.globals.(neg).Term.definition with
             | Term.Primitive (Term.Interval_negation ep) -> ep = names
             | _ -> false -> (
          match Eval.observed_spine st negated with
          | [ Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } ] ->
              let right = Eval.force_operand st right in
              let left = Eval.force_operand st left in
              select variable left right
          | _ -> value)
      | _ -> value)
  | _ -> value

(* Substitute one interval level in a checked wall. Carry the substitution
   through environments and neutral arguments without opening binders. Only
   recompute a changed head when we know how to replay its eliminations.
   The memo is private to this endpoint and compares physical nodes.
   Keep the direct-slot restriction for standalone substitution. Later
   conversions there rely on sharing established by the full readback. *)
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
         && eligible value -> (
      let exception Full in
      let start = st.fuel in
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
        | Term.VDef (_, [])
        | Term.VFlex (_, [])
        | Term.VLit _
        | Term.VLevel (_, []) ->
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
        | Term.VField_transport (i, xs) -> (
            let ys = spine depth xs in
            if ys == xs then v
            else if i < 0 || i >= st.global_count || st.globals.(i).Term.sealed
            then raise Full
            else
              match (st.globals.(i).Term.definition, v) with
              | (Term.Axiom | Term.Datatype _), Term.VDef _ -> Term.VDef (i, ys)
              | ( Term.Primitive
                    ( Term.Interval_negation _ | Term.Interval_min
                    | Term.Interval_max | Term.Partial_union _ | Term.Path_apply
                    | Term.Kan (Term.Transport, _) ),
                  _ ) ->
                  Eval.reapply st i ys
              (* An unapplied wall can capture the restricted variable in
                 an argument. Replay the changed spine, then reduce its
                 enclosing composition with the new extent. *)
              | ( ( Term.Function _
                  | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _))
                    ),
                  Term.VDef _ )
                when nested ->
                  Eval.reapply st i ys
              | _ -> raise Full)
        | Term.VSort (Term.VUniverse a | Term.VStrict a | Term.VProposition a)
          ->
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
            else if i < 0 || i >= st.global_count || st.globals.(i).Term.sealed
            then raise Full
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
      with Full -> None)
  | _ -> None

(* A projected partial element can close over an entire binary system.
   Select the branch before quoting its field. Like [Eval.partial_union],
   pass canonical evidence even when the chosen function stays neutral.
   Its result can still depend on the point being substituted.
   Only the conversion scope needs to be active. Even after a solve,
   [face_branch] decides from the current operands and map. It neither
   reads an earlier opening nor makes one available for reuse. *)
let projected_face st names level map value =
  match (map, value) with
  | ( [ _ ],
      Term.VLam
        ( binder,
          {
            Term.env = system :: _;
            body =
              Term.Proj
                ( Term.App (Term.Var 1, Term.App (Term.Def proof, Term.Var 0)),
                  field,
                  projection );
          } ) )
    when proof = Term.erased
         && st.Term.call_inference = Term.Unique
         && st.scope.opening_at >= 0
         && (not st.scope.reading_line)
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match Eval.force_operand st system with
      | Term.VDef (id, _) as system
        when id = st.faces.union && id >= 0 && id < st.global_count -> (
          let head = st.globals.(id) in
          match head.definition with
          | Term.Primitive (Term.Partial_union kit)
            when (not head.sealed) && kit = names ->
              let branch = face_branch st names level map system in
              if branch == system then Null
              else
                let call = Term.App (Term.Var 1, Term.Def Term.erased) in
                let body = Term.Proj (call, field, projection) in
                This
                  (Term.VLam
                     ( binder,
                       { Term.env = [ { Term.operand_raw = branch } ]; body } ))
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* In a short conversion, constructing the scope proof can cost more
   than quoting the operand. Wait 8,192 further steps after the capture
   threshold and retain the ordinary path outside conversion scopes. *)
let expensive_face st =
  st.Term.scope.opening_at >= 0 && st.fuel <= st.scope.capture_after - 8192

(* A quoted Glue side can expose the entire split as syntax. A literal
   pair needs only the field under observation. Keep this rule local to
   checked, visible record constructors and their declared projections. *)
let pair_component st field projection = function
  | Term.Lam (_, Term.App (Term.App (Term.Con mk, first), second))
    when (field = 0 || field = 1)
         && mk >= 0 && mk < st.Term.global_count && mk <> st.nat_suc
         && not st.globals.(mk).sealed -> (
      match st.globals.(mk).definition with
      | Term.Constructor { Term.datatype; fields = 2; _ } -> (
          let owner = Term.global st datatype in
          match owner.definition with
          | Term.Datatype info
            when (not owner.sealed) && info.record && info.defined
                 && Array.length info.projections = 2
                 && info.projections.(field) = projection
                 && not (Term.irrelevant_field info field) ->
              This (if field = 0 then first else second)
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* The first capture is i. Check the exact (~ i, i) prefix and the
   interval kit before choosing a branch at the assigned endpoint. *)
let complementary_faces st names = function
  | Term.App
      ( Term.App
          ( Term.App (Term.Def union, Term.Def level),
            Term.App (Term.Def neg, Term.Var 1) ),
        Term.Var 1 )
    when level = Term.erased
         && union = st.Term.faces.union
         && union >= 0 && union < st.global_count && neg >= 0
         && neg < st.global_count -> (
      let head = st.globals.(union) and inverse = st.globals.(neg) in
      (not (head.sealed || inverse.sealed))
      &&
      match (head.definition, inverse.definition) with
      | ( Term.Primitive (Term.Partial_union u),
          Term.Primitive (Term.Interval_negation n) ) ->
          u = names && n = names && names.zero >= 0
          && names.zero < st.global_count
          && names.one >= 0
          && names.one < st.global_count
          && st.globals.(names.zero).definition
             = Term.Primitive Term.Interval_zero
          && st.globals.(names.one).definition
             = Term.Primitive Term.Interval_one
      | _ -> false)
  | _ -> false

(* Slot zero will be replaced. Mark any other slot that might contain
   the assigned variable. Only inspect the selected syntax when at
   least one such slot exists. A mask overflow keeps the ordinary walk.
   Return the number of cells to charge, or zero on a miss. The cells are
   observed. *)
let rec face_slots variable term index uncertain = function
  | [] ->
      if uncertain = 0 || Eval.term_slots 2 term land uncertain = 0 then index
      else 0
  | _ when index >= 48 || index >= Sys.int_size - 1 -> 0
  | { Term.operand_raw = Term.VRigid (i, []) } :: tail when i <> variable ->
      face_slots variable term (index + 1) uncertain tail
  | { Term.operand_raw = Term.VDef (_, []) } :: tail ->
      face_slots variable term (index + 1) uncertain tail
  | _ :: tail ->
      face_slots variable term (index + 1) (uncertain lor (1 lsl index)) tail

let glue_field st names level map value =
  match (map, value) with
  | ( [ (variable, point) ],
      Term.VLam
        ( _,
          {
            Term.env = cell :: tail;
            body =
              Term.Proj
                ( Term.App
                    ( Term.App (Term.App (Term.App (faces, _), left), right),
                      Term.Def proof ),
                  field,
                  projection );
          } ) )
    when (match Eval.force_operand st cell with
         | Term.VRigid (k, []) -> k = variable && k >= 0 && k < level
         | _ -> false)
         && proof = Term.erased
         && st.Term.call_inference = Term.Unique
         && expensive_face st && Eval.can_reuse_opening st
         && complementary_faces st names faces -> (
      match
        pair_component st field projection (if point then right else left)
      with
      | Null -> Null
      | This term ->
          let cells =
            face_slots variable term 1 0 (Eval.observed_fields st tail)
          in
          if cells = 0 then Null
          else (
            Term.charge st (cells + 1);
            let endpoint =
              Term.VDef ((if point then names.one else names.zero), [])
            in
            let evidence = Term.VDef (Term.erased, []) in
            (* The branch proof and the outer proof precede the captures. *)
            This
              (Eval.eval st
                 ({ Term.operand_raw = evidence }
                 :: { Term.operand_raw = evidence }
                 :: { Term.operand_raw = endpoint }
                 :: tail)
                 term)))
  | _ -> Null

(* [value] with the variables of [map] replaced by their endpoints. *)
let substitute st names level map value (quote @ local) =
  match map with
  | [] -> value
  | _ -> (
      let read value =
        let env = face_environment names level map in
        Eval.eval st env (quote value)
      in
      let expensive = expensive_face st in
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

(* Share the full readback across sibling maps, still evaluating it
   separately in each environment. Between maps a successful solve
   increments [solved]. A failed trial restores both solutions and count.
   Neither quotation nor its guard escapes this comparison. *)
let compare_faces st names level maps left right (compare @ local) =
  let specialize () =
    st.Term.operand_capture = None && not (Eval.rewriting_active st)
  in
  let multiple = match maps with _ :: _ :: _ -> true | _ -> false in
  let operand value =
    let saved = ref None in
    fun map env ->
      if map = [] then value
      else if not (specialize ()) then
        Eval.eval st env (Eval.quote st level value)
      else
        let branch = face_branch st names level map value in
        match
          (* A retained path can already dominate this comparison's
             readback cost before the first expensive reduction. *)
          if
            branch != value || expensive_face st
            || st.retain_calls
               && st.scope.retained_at = st.retractions
               && Array.length st.scope.retained > 0
          then restrict_face_operand st ~nested:true names level map branch
          else None
        with
        | Some v -> v
        | None ->
            let body =
              if (not multiple) || branch != value then
                Eval.quote st level branch
              else
                match !saved with
                | Some (solved, body) when st.solved = solved -> body
                | _ ->
                    let body = Eval.quote_faces st level value in
                    saved := Some (st.solved, body);
                    body
            in
            Eval.eval st env body
  in
  let left = operand left and right = operand right in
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
