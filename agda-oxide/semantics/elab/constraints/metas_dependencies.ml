let closed, settle = Metas_closed.(closed, settle)

(* No trial, rewriting, or line under construction changes what a value of
   the store means here. *)
let[@inline] plain_store (core : Term.t) =
  core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && core.solution_trail = None
  && not (core.scope.reading_line || core.scope.reading_endpoint)

(* The same outside an opaque block, in a file without cubical paths. *)
let[@inline] plain_file (core : Term.t) ~block =
  core.faces.path < 0 && block < 0 && plain_store core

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
  && core.retain_calls && plain_store core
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

(* A dependent pair can repeat a transport proof in both fields.
   Check completed, distinct blocked heads before opening their
   operands. Repeated heads rarely repay a scan of the store.
   On uncertainty keep the full query. *)
let distinct_blocked (core : Term.t) ~block solution =
  let completed id = id >= 0 && id < core.scope.completed_globals in
  match solution with
  | Term.VCon
      ( _,
        [
          { Term.operand_raw = Term.VBlocked (left, Term.EApp _ :: _, a) };
          { Term.operand_raw = Term.VBlocked (right, Term.EApp _ :: _, b) };
        ] ) ->
      core.call_inference = Term.Unique
      && core.retain_calls && plain_file core ~block && a = Term.rigid
      && b = Term.rigid && left <> right && completed left && completed right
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

(* A record of functions, some of them still suspended calls. *)
let function_record = function
  | Term.VCon
      ( _,
        ({ Term.operand_raw = Term.VLam _ }
         :: { Term.operand_raw = Term.VLam _ }
         :: _ as fields) ) ->
      List.compare_length_with fields 16 <= 0
      && List.for_all
           (fun cell ->
             match cell.Term.operand_raw with
             | Term.VLam _ | Term.VCall _ -> true
             | _ -> false)
           fields
  | _ -> false

(* A structure argument and a parameter can be shared by every method.
   Count only the bounded run of lambdas in reverse field order. *)
let shared_structure (core : Term.t) fields =
  let rec methods n = function
    | { Term.operand_raw = Term.VLam _ } :: rest when n < 16 ->
        methods (n + 1) rest
    | [
        { Term.operand_raw = Term.VRigid _ };
        { Term.operand_raw = Term.VCall (id, _, _) };
      ] ->
        n >= 4 && id >= 0 && id < core.scope.completed_globals
    | _ -> false
  in
  methods 0 fields

let closed_record (core : Term.t) ~block pending solution =
  if
    core.call_inference = Term.Unique
    && function_record solution && plain_file core ~block
  then
    let wide_record =
      match solution with
      | Term.VCon (_, _ :: _ :: _ :: _ :: _) -> true
      | _ -> false
    in
    closed ~wide_record core pending solution
  else
    match solution with
    (* A nested record and its builder can repeat the same proof in
       several methods. Rule out pending metas before opening them. *)
    | Term.VCon
        ( _,
          [
            { Term.operand_raw = Term.VCon (_, _ :: _) };
            { Term.operand_raw = Term.VCall (id, _ :: _, _) };
          ] ) ->
        core.call_inference = Term.Unique
        && core.retain_calls && id >= 0
        && id < core.scope.completed_globals
        && plain_file core ~block
        && Metas_closed.settled_store core pending
    | Term.VCon (_, ({ Term.operand_raw = Term.VLam _ } :: _ as fields))
      when core.call_inference = Term.Unique
           && core.retain_calls && plain_file core ~block
           && shared_structure core fields ->
        (* A different local obligation may still be waiting. Inspect
           these methods and the inputs of their completed structure
           before expanding its proofs in the ordinary readback. *)
        Metas_closed.settled_store core pending
        || closed ~observed:true core pending solution
    | _ ->
        distinct_blocked core ~block solution
        && closed ~observed:true core pending solution

(* A nested pair can still look open at the readback cutoff. Inspect
   the original solved application, including its captures and arguments,
   before expanding the same dependent fields at every settlement. *)
let closed_pair (core : Term.t) ~block pending original solution =
  match (original, solution) with
  | ( Term.VFlex (id, _),
      Term.VCon (_, [ { Term.operand_raw = Term.VCon (_, [ _; _ ]) }; _ ]) ) ->
      core.call_inference = Term.Lossy
      && plain_file core ~block && Term.meta_solved core id
      && closed core pending original
  | _ -> false

(* The bounded readback can stop before a closed proof ends. Inspect
   the solved application, including its captures and the arguments to
   its original spine. Uncertainty keeps the pair for the next pass. *)
let closed_map (core : Term.t) ~block pending original solution =
  match (original, solution) with
  | Term.VFlex (id, _), Term.VCon (_, [ _; _ ]) ->
      core.call_inference = Term.Unique
      && core.retain_calls && plain_file core ~block && bounded_map solution
      && Term.meta_solved core id
      && closed ~observed:true core pending original
  | _ -> false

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
  | Term.VDef (_, (_ :: _ :: _ as spine)) ->
      core.call_inference = Term.Lossy
      && plain_file core ~block && core.postponed = []
      && List.compare_length_with spine 8 <= 0
      && closed core pending record
  | _ -> false
