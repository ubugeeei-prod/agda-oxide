(* A constructor carrying a whole proof can exceed the local readback
   limit even when all of its fields are closed. Inspect the syntax and
   captures of each lambda without substituting the same closed argument at
   every use. Visit local definitions and solved metas once. Any uncertainty
   retains the obligation for ordinary settlement.

   For instance search, [pending] selects dependencies not yet
   observed. A call can be bounded by its arguments and checked
   definition. Include the body of every local definition. *)
let closed ?(observed = false) core pending solution =
  let first = core.Term.scope.completed_globals in
  let past = core.scope.completed_metas in
  let n = Term.global_count core - first and m = Term.meta_count core - past in
  let exception Unknown in
  let left = ref (if observed then 1 lsl 22 else 1 lsl 21) in
  let spend depth =
    if depth > 256 || !left = 0 then raise_notrace Unknown;
    decr left;
    if !left land 63 = 0 then Term.tick core
  in
  (* At group completion all older metas were solved or frozen. A
     parameter is stable only while both frozen and kept. Reject a
     subsequent assignment to such a parameter even if it looks solved. *)
  (* Repeated checks extend the settled prefix instead of rescanning it. *)
  let stable limit =
    let scope = core.scope in
    let rec settle i =
      i >= limit
      ||
      (if i land 63 = 0 then Term.tick core;
       match core.metas.(i) with
       | { solution = None; frozen = true; _ } ->
           scope.settled_open <- i :: scope.settled_open;
           scope.settled_metas <- i + 1;
           settle (i + 1)
       | { solution = Some _; frozen = false; _ } ->
           scope.settled_metas <- i + 1;
           settle (i + 1)
       | _ -> false)
    in
    settle scope.settled_metas
    && List.for_all
         (fun i ->
           i >= limit
           ||
           match core.metas.(i) with
           | { solution = None; frozen = true; _ } -> not (pending i)
           | _ -> false)
         scope.settled_open
  in
  let check () =
    (* Definitions and metas have disjoint offsets. Publish only on
       return. A cycle still in progress gives no witness. *)
    let seen = Bytes.make (n + m) ' ' in
    let once i run =
      match Bytes.get seen i with
      | 'x' -> ()
      | '.' -> raise_notrace Unknown
      | _ ->
          Bytes.set seen i '.';
          run ();
          Bytes.set seen i 'x'
    in
    let rec global depth id =
      spend depth;
      if id >= Term.global_count core then raise_notrace Unknown;
      if id < 0 then (if id <> Term.erased then raise_notrace Unknown)
      else if id >= first then
        once (id - first) (fun () ->
            let g = Term.global core id in
            if g.sealed then raise_notrace Unknown;
            match g.definition with
            | Term.Datatype _ | Term.Constructor _ -> ()
            | Term.Function { tree = Some tree; constant; builtin = None } ->
                Option.iter (value (depth + 1)) constant;
                body (depth + 1) 0 tree
            | _ -> raise_notrace Unknown)
    and meta depth id =
      if id < 0 || id >= Term.meta_count core then raise_notrace Unknown;
      if id >= past then
        once
          (n + id - past)
          (fun () ->
            match core.metas.(id).solution with
            | Some v -> value (depth + 1) v
            | None ->
                if pending id || not (observed || Term.meta_frozen core id) then
                  raise_notrace Unknown)
    and body depth slots tree =
      spend depth;
      match tree with
      | Term.Body t -> term (depth + 1) slots t
      | Term.Bind rest -> body depth (slots + 1) rest
      | Term.Bound (t, rest) ->
          term (depth + 1) slots t;
          body depth (slots + 1) rest
      | _ -> raise_notrace Unknown
    and term depth slots t =
      spend depth;
      let d = depth + 1 in
      match t with
      | Term.Var i -> if i < 0 || i >= slots then raise_notrace Unknown
      | Term.Lit _ -> ()
      | Term.Con id | Term.Def id -> global d id
      | Term.Meta id -> meta d id
      | Term.Proj (r, _, p) ->
          term d slots r;
          global d p
      | Term.Lam (_, b) -> term depth (slots + 1) b
      | Term.App (a, b) ->
          term d slots b;
          term depth slots a
      | Term.Pi (_, a, b) ->
          term d slots a;
          term depth (slots + 1) b
      | Term.Sort (Term.Universe u | Term.Proposition u | Term.Strict u) ->
          term d slots u
      | Term.Sort _ -> ()
    and operand depth cell = value depth cell.Term.operand_raw
    and closure depth (c : Term.closure) =
      let size =
        List.fold_left
          (fun slots cell ->
            operand depth cell;
            slots + 1)
          0 c.env
      in
      term depth (size + 1) c.body
    and value depth v =
      spend depth;
      let d = depth + 1 in
      match v with
      | Term.VLam (_, c) -> closure d c
      | Term.VCon (_, fields) -> List.iter (operand d) fields
      | Term.VRigid (_, args) -> spine d args
      | Term.VFlex (i, args) ->
          meta d i;
          spine d args
      | Term.VDef (i, args) ->
          global d i;
          spine d args
      | Term.VLit _ | Term.VLevel (_, []) -> ()
      (* Force follows the reduct. For a suspended call, check its
         argument spine only when the body has already been settled. *)
      | Term.VCall (i, args, Term.VPending p)
        when i = p.callee && p.arguments == args && i >= 0 && i < first ->
          spine d args
      | Term.VCall (i, args, _) when observed ->
          global d i;
          spine d args
      | Term.VBlocked (i, args, blocker)
        when observed
             && (blocker = Term.rigid
                || Term.is_undefined blocker
                   && Term.undefined_function blocker < first) ->
          global d i;
          spine d args
      | Term.VCall (_, _, result) -> value d result
      | Term.VLevel (_, atoms) -> List.iter (fun (x, _) -> value d x) atoms
      | Term.VSort (Term.VUniverse t | Term.VStrict t | Term.VProposition t) ->
          value d t
      | Term.VSort _ -> ()
      | Term.VPi (_, v, c) ->
          value d v;
          closure d c
      | Term.VBlocked _ | Term.VPending _ | Term.VField_transport _ ->
          raise_notrace Unknown
    and spine depth args =
      List.iter
        (function
          | Term.EApp a -> operand depth a | Term.EProj (_, p) -> global depth p)
        args
    in
    value 0 solution
  in
  first >= 0 && past >= 0
  && past <= 1 lsl 20
  && n >= 0 && n <= 16384 && m >= 0 && m <= 16384 && stable past
  && match check () with () -> true | exception Unknown -> false

(* Pruning one input of [?m Γ y x] leaves [λ x → ?n Γ x]. Check
   the entire prefix of variables up to the size of the environment. *)
let pruned_map (core : Term.t) env body =
  let rec prefix i = function
    | Term.App (fn, Term.Var j) when i = j && i <= 64 ->
        Term.tick core;
        prefix (i + 1) fn
    | Term.Meta m ->
        i > 2 && m >= 0
        && m >= core.scope.completed_metas
        && m < Term.meta_count core
        && Term.meta_solved core m
        && List.compare_length_with env (i - 1) = 0
    | _ -> false
  in
  match body with Term.App (fn, Term.Var 0) -> prefix 2 fn | _ -> false

(* Applied maps can duplicate a proof in a pair or a pruned function.
   The solved count is only a hint to try a full store scan. *)
let costly_map (core : Term.t) ~block solution =
  block < 0
  && core.call_inference = Term.Unique
  && core.retain_calls
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && core.solution_trail = None
  && (not (core.scope.reading_line || core.scope.reading_endpoint))
  && Term.solved_count core = Term.meta_count core
  &&
  match solution with
  | Term.VCon
      ( _,
        [
          { Term.operand_raw = Term.VCall (_, _ :: _, Term.VDef _) };
          {
            Term.operand_raw =
              Term.VCall
                (_, _ :: _, (Term.VCon (_, _ :: _) | Term.VDef (_, _ :: _)));
          };
        ] ) ->
      true
  | Term.VLam
      ( { visibility = Term.Explicit; erased = false; irrelevant = false; _ },
        { env; body } ) ->
      pruned_map core env body
  | _ -> false

(* The applied map may have exposed a variable or a blocked call.
   Its proofs and the enclosing lambda can repeat the same large
   arguments. Inspect the shape without forcing either operand. *)
let paired_map = function
  | Term.VCon
      ( _,
        [
          {
            Term.operand_raw =
              ( Term.VRigid (_, Term.EApp _ :: _)
              | Term.VBlocked (_, Term.EApp _ :: _, _) );
          };
          { Term.operand_raw = Term.VCon (_, [ _; _ ]) };
        ] ) ->
      true
  | _ -> false

(* A blocked transport can hide a large family, even when the final
   witness is just a unary constructor. Two blocked fields need the full
   query: leaving a closed pair pending can withhold the solution that a
   later definition compares against. *)
let bounded_map = function
  | Term.VCon
      ( _,
        [
          { Term.operand_raw = Term.VBlocked (_, Term.EApp _ :: _, _) };
          {
            Term.operand_raw =
              ( Term.VRigid (_, [])
              | Term.VCon (_, [ _ ])
              | Term.VCall (_, Term.EApp _ :: _, Term.VCon (_, [ _; _ ])) );
          };
        ] ) ->
      true
  | Term.VCon
      ( _,
        [
          {
            Term.operand_raw =
              Term.VCall (_, _ :: _, Term.VRigid _) | Term.VCon (_, [ _; _ ]);
          };
          { Term.operand_raw = Term.VCall (_, _ :: _, Term.VDef _) };
        ] ) ->
      true
  | Term.VCon
      (_, [ { Term.operand_raw = pair }; { Term.operand_raw = Term.VLam _ } ])
    ->
      paired_map pair
  | pair -> paired_map pair

let distinct_blocked core ~block solution =
  match solution with
  (* A dependent pair can repeat a transport proof in both fields.
     Check completed, distinct blocked heads before opening their
     operands. Repeated heads rarely repay a scan of the store.
     On uncertainty keep the full query. *)
  | Term.VCon
      ( _,
        [
          { Term.operand_raw = Term.VBlocked (f, Term.EApp _ :: _, a) };
          { Term.operand_raw = Term.VBlocked (g, Term.EApp _ :: _, b) };
        ] )
    when core.Term.call_inference = Term.Unique
         && core.retain_calls && core.faces.path < 0 && block < 0
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && core.solution_trail = None
         && (not (core.scope.reading_line || core.scope.reading_endpoint))
         && a = Term.rigid && b = Term.rigid && f <> g && f >= 0
         && f < core.scope.completed_globals
         && g >= 0
         && g < core.scope.completed_globals ->
      true
  | _ -> false

(* Even when an open argument prevents certifying the entire solution,
   a sibling pair can carry a large closed proof. Follow the ordinary
   readback order through the two blocked calls. Limit only the extra
   probes. Every unproved subtree gets the full pending query. *)
let blocked_readback core pending level solution =
  let query = Eval.Readback.Pending pending in
  let left = ref 16 in
  let rec visit depth level value =
    let full () = Eval.readback_has_meta core level pending value in
    if !left = 0 then full ()
    else (
      decr left;
      match value with
      | Term.VBlocked (_, _, blocker) when depth < 2 && blocker = Term.rigid ->
          Eval.readback_occurs core query (visit (depth + 1)) level value
      | Term.VCon (_, [ _; _ ]) ->
          (not (closed ~observed:true core pending value)) && full ()
      | _ -> full ())
  in
  Eval.readback_occurs core query (visit 0) level solution

let closed_record core ~block pending solution =
  match solution with
  | Term.VCon
      ( _,
        ({ Term.operand_raw = Term.VLam _ }
         :: { Term.operand_raw = Term.VLam _ }
         :: _ as fields) )
    when core.Term.call_inference = Term.Unique
         && core.faces.path < 0 && block < 0
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && core.solution_trail = None
         && (not core.scope.reading_line)
         && (not core.scope.reading_endpoint)
         && List.compare_length_with fields 16 <= 0
         && List.for_all
              (fun cell ->
                match cell.Term.operand_raw with
                | Term.VLam _ | Term.VCall _ -> true
                | _ -> false)
              fields ->
      closed core pending solution
  | _ ->
      distinct_blocked core ~block solution
      && closed ~observed:true core pending solution

let ordinary_retries (e : Session.state) =
  e.core.faces.path < 0
  && e.core.call_inference = Term.Lossy
  && not (Options.sized_types e.options || Options.cumulativity e.options)

(* A nested pair can still look open at the readback cutoff. Inspect
   the original solved application, including its captures and arguments,
   before expanding the same dependent fields at every settlement. *)
let closed_pair (core : Term.t) ~block pending original solution =
  match (original, solution) with
  | ( Term.VFlex (id, _),
      Term.VCon (_, [ { Term.operand_raw = Term.VCon (_, [ _; _ ]) }; _ ]) )
    when core.call_inference = Term.Lossy
         && core.faces.path < 0 && block < 0
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && core.solution_trail = None
         && (not (core.scope.reading_line || core.scope.reading_endpoint))
         && Term.meta_solved core id ->
      closed core pending original
  | _ -> false

(* The bounded readback can stop before a closed proof ends. Inspect
   the solved application, including its captures and the arguments to
   its original spine. Uncertainty keeps the pair for the next pass. *)
let closed_map (core : Term.t) ~block pending original solution =
  match (original, solution) with
  | Term.VFlex (id, _), Term.VCon (_, [ _; _ ])
    when core.call_inference = Term.Unique
         && core.retain_calls && core.faces.path < 0 && block < 0
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && core.solution_trail = None
         && (not (core.scope.reading_line || core.scope.reading_endpoint))
         && bounded_map solution && Term.meta_solved core id ->
      closed ~observed:true core pending original
  | _ -> false

let settled_pair (e : Session.state) (obligation : Session.obligation) solution
    =
  let pending i = not (Session.Ids.mem e.session.kept_types i) in
  let block = e.unfolding.block in
  if ordinary_retries e then
    closed_pair e.core ~block pending obligation.obligation_meta solution
  else closed_map e.core ~block pending obligation.obligation_meta solution

(* A pair of proofs can outlive a single settlement. When the field's
   type is a call returning a function, opening a lambda to compare it
   again can repeat the whole proof. Further assignments preserve a
   completed equality. Keep the witness on the parent, never on a
   newly adopted field. Adding a helper in this group preserves the
   equation. Completing the group advances the prefix, and withholding
   a definition advances the retraction count. *)
let check_costly_field ~minimum (st : Term.t) check obligation path value
    expected =
  if
    path > 0 && st.solution_trail = None && st.operand_capture = None
    && (not (Eval.rewriting_active st))
    && (not st.scope.reading_line)
    && not st.scope.reading_endpoint
  then (
    let epoch = st.retractions and scope = st.scope in
    let prior =
      match obligation.Session.obligation_field with
      | This (gen, stamp, globals, depth, key)
        when stamp = epoch && depth = st.depth && gen = scope.generation
             && globals = scope.completed_globals ->
          key
      | _ -> 0
    in
    (* Field paths are positive and use six bits per child. A negative
         parent denotes completed checks of exactly its first two children.
         Neither child can evict the other on the next traversal. *)
    let pair = match path land 63 with 1 | 2 -> -(path lsr 6) | _ -> 0 in
    if prior = path || (pair < 0 && prior = pair) then Term.tick st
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
        let key = if pair < 0 && prior = path lxor 3 then pair else path in
        obligation.obligation_field <-
          This (scope.generation, epoch, scope.completed_globals, depth, key))
  else ignore (check obligation value expected)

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

(* A record family can contain a large proof under a lambda. Before
   opening it, look for a pending level in the nearest arguments. Only a
   positive answer can replace the ordinary read of the whole domain. *)
let open_record_level core level pending = function
  | Term.VDef (_, spine)
    when core.Term.call_inference = Term.Lossy
         && core.faces.path < 0
         && core.operand_capture = None
         && not (Eval.rewriting_active core) ->
      let rec scan remaining = function
        | _ when remaining = 0 -> false
        | Term.EApp ({ operand_raw = Term.VLevel (_, _ :: _) } as arg) :: rest
          ->
            Term.tick core;
            Eval.readback_has_meta core level pending
              (Eval.force_operand core arg)
            || scan (remaining - 1) rest
        | _ :: rest -> scan (remaining - 1) rest
        | [] -> false
      in
      scan 8 spine
  | _ -> false

(* Opening the family of a dependent pair can substitute entire proofs
   at every use. After the level lookahead, check the syntax and captured
   values of this record domain first. Fall back to readback on any
   unknown dependency. *)
let closed_record_domain (core : Term.t) ~block pending record =
  match record with
  | Term.VDef (_, (_ :: _ :: _ as spine))
    when core.call_inference = Term.Lossy
         && block < 0 && core.faces.path < 0
         && core.operand_capture = None
         && core.solution_trail = None && core.postponed = []
         && (not (core.scope.reading_line || core.scope.reading_endpoint))
         && (not (Eval.rewriting_active core))
         && List.compare_length_with spine 8 <= 0 ->
      closed core pending record
  | _ -> false
