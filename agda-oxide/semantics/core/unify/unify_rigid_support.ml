(* Which variables a value depends on, read to decide the arguments that a
   metavariable can drop. *)

let rec contains st variable (heads @ local) =
  match heads with
  | [] -> false
  | head :: rest ->
      Term.tick st;
      head = variable || contains st variable rest

(* Prune a neutral argument if it contains a rigid variable absent from
   the result. A constructor may lose that variable when matched. Follow
   upstream [hasBadRigid] and treat primitives as matchable as well. *)
let clause_neutral st head =
  match (Term.global st head).Term.definition with
  | Term.Function { Term.builtin = None; _ } -> true
  | _ -> false

(* Postulates and datatypes are neutral at every arity. *)
let type_former st head =
  match (Term.global st head).Term.definition with
  | Term.Axiom | Term.Datatype _ -> true
  | _ -> false

(* A clause can be stuck on a sealed call in its scrutinee. Follow
   the blocker recorded by evaluation, including under another such
   call. An ordinary forward declaration can still acquire clauses. *)
let sealed_blocker st head blocker =
  Term.is_undefined blocker && head >= 0
  && st.Term.operand_capture = None
  && (not (Eval.rewriting_active st))
  && clause_neutral st head
  &&
  let g = Term.global st (Term.undefined_function blocker) in
  g.Term.sealed
  &&
  match g.definition with
  | Term.Function { tree = None; builtin = None; _ } -> true
  | _ -> false

(* Whether every variable of [value] is bound or in [mentioned], judged
   from its calls without unfolding them. A reduct has no variable that its
   call lacks, and the solution of a metavariable is closed. Stop after a
   fixed number of nodes and answer [false], which decides nothing. *)
let within st level mentioned value =
  let remaining = stack_ (ref 128) in
  let rec inside scope value =
    Term.tick st;
    decr remaining;
    !remaining > 0
    &&
    match value with
    | Term.VRigid (head, spine) ->
        (head >= level || contains st head mentioned)
        && spine_inside scope spine
    | Term.VCall (_, spine, _)
    | Term.VPending { Term.arguments = spine; _ }
    | Term.VDef (_, spine)
    | Term.VBlocked (_, spine, _)
    | Term.VFlex (_, spine) ->
        spine_inside scope spine
    | Term.VCon (_, fields) -> fields_inside scope fields
    | Term.VLam (_, body) -> under scope body
    | Term.VPi (_, domain, body) -> inside scope domain && under scope body
    | Term.VLit _ -> true
    | _ -> false
  and under scope body =
    inside (scope + 1) (Eval.instantiate st body (Term.VRigid (scope, [])))
  and fields_inside scope = function
    | [] -> true
    | field :: rest ->
        inside scope (Eval.force_operand st field) && fields_inside scope rest
  and spine_inside scope = function
    | [] -> true
    | Term.EApp argument :: rest ->
        inside scope (Eval.force_operand st argument) && spine_inside scope rest
    | Term.EProj _ :: rest -> spine_inside scope rest
  in
  inside level value [@nontail]

exception Pruning_limit

(* The steps for finding a rigid occurrence that lets pruning drop an
   argument. A search that stops early keeps the argument, and a hidden
   argument that depends on it can then stay unsolved. Decision 3859. *)
let pruning_steps = 65_536

let outside ~floor st level mentioned value =
  (* Whether a variable outside the result occurs definitely rigidly.
     Bound variables of lambdas and function types never count. Arguments
     of a call blocked on a metavariable or on missing clauses may still
     disappear. An irrelevant argument is equal to every other value of
     its type, so its variables are not definitely rigid either. Upstream
     calls this [rigidVarsNotContainedIn]. *)
  let rec forbidden scope value =
    Term.tick st;
    if st.Term.fuel <= floor then raise Pruning_limit;
    Term.enter st;
    let found =
      match Eval.force st value with
      | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
      | Term.VRigid (head, spine) ->
          (head < level && not (contains st head mentioned))
          || forbidden_spine scope spine
      | Term.VDef (head, _) when head = Term.erased -> false
      | Term.VDef (_, spine) -> forbidden_spine scope spine
      | Term.VBlocked (head, spine, blocker) ->
          (blocker = Term.rigid || sealed_blocker st head blocker)
          && forbidden_spine scope spine
      | Term.VCon (_, fields) ->
          List.exists
            (fun field ->
              let field = Eval.force_operand st field in
              forbidden scope field)
            fields
      | Term.VLam (_, body) -> under scope body
      | Term.VPi (_, domain, body) -> forbidden scope domain || under scope body
      | Term.VSort
          ( Term.VUniverse sort_level
          | Term.VProposition sort_level
          | Term.VStrict sort_level ) ->
          forbidden scope sort_level
      | Term.VLevel (_, atoms) ->
          List.exists (fun (atom, _) -> forbidden scope atom) atoms
      | Term.VSort
          ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
          | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
            )
      | Term.VLit _ | Term.VFlex _ ->
          false
    in
    st.Term.depth <- st.depth - 1;
    found
  and under scope body =
    forbidden (scope + 1) (Eval.instantiate st body (Term.VRigid (scope, [])))
  and forbidden_spine scope = function
    | [] -> false
    | Term.EApp argument :: rest ->
        let argument = Eval.force_operand st argument in
        forbidden scope argument || forbidden_spine scope rest
    | Term.EProj _ :: rest -> forbidden_spine scope rest
  in
  (* A neutral head contributes only its arguments. *)
  match value with
  | Term.VDef (head, spine) when head <> Term.erased ->
      forbidden_spine level spine
  | Term.VBlocked (head, spine, blocker)
    when blocker = Term.rigid || sealed_blocker st head blocker ->
      forbidden_spine level spine
  | _ -> forbidden level value

let rigid_outside st level mentioned value =
  outside ~floor:(-1) st level mentioned value

(* Pruning is optional. Only an actual rigid occurrence can justify
   dropping the input. Keep it if a retained proof takes too long to
   unfold, without catching exhaustion of the global budget. *)
let prunable st level mentioned value =
  let depth = st.Term.depth in
  let floor =
    if st.retain_calls && st.faces.path < 0 && st.call_inference = Term.Unique
    then st.fuel - pruning_steps
    else -1
  in
  try outside ~floor st level mentioned value
  with Pruning_limit ->
    st.depth <- depth;
    false

(* An equation [?F Γ (q x) (q y) = f (?s Γ x y)] can duplicate the
   arguments of a postulate throughout a solved proof. Keep completed
   names when reading the support of the right-hand side. This can only
   keep additional arguments, never justify dropping a new one. *)
let pruning_variables st level spine value =
  let quote =
    match (spine, value) with
    (* Two mapped inputs can reappear under a different map in a
       blocked binary operation. Its proof may duplicate both images.
       Keeping their arguments can only enlarge the support. *)
    | ( Term.EApp { operand_raw = Term.VCall (i, _ :: _, _) }
        :: Term.EApp { operand_raw = Term.VCall (j, _ :: _, _) }
        :: _,
        Term.VBlocked
          ( head,
            Term.EApp { operand_raw = Term.VCall (a, _ :: _, _) }
            :: Term.EApp { operand_raw = Term.VCall (b, _ :: _, _) }
            :: _,
            _ ) )
      when i = j && a = b && i >= 0 && a >= 0 && head >= 0
           && i < st.Term.scope.completed_globals
           && a < st.scope.completed_globals
           && head < st.scope.completed_globals
           && st.call_inference = Term.Lossy
           && st.faces.path < 0 && st.retain_calls
           && (not (st.scope.reading_line || st.scope.reading_endpoint))
           && st.operand_capture = None
           && not (Eval.rewriting_active st) ->
        Eval.quote_signature
    (* A retained map can occur both as a non-variable input and
       as the last index of the target. Keep its original arguments
       when computing support, even if its body drops some of them. *)
    | ( Term.EApp { operand_raw = Term.VCall (i, _ :: _, _) } :: _,
        Term.VDef
          ( r,
            [
              Term.EApp { operand_raw = Term.VCall (j, _ :: _, _) };
              Term.EApp _;
              Term.EApp _;
              Term.EApp _;
            ] ) )
      when i = j && i >= 0
           && i < st.Term.scope.completed_globals
           && r >= 0
           && r < st.scope.completed_globals
           && st.call_inference = Term.Lossy
           && st.faces.path < 0 && st.retain_calls
           && (not (st.scope.reading_line || st.scope.reading_endpoint))
           && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           &&
           match (Term.global st r).definition with
           | Term.Datatype { indices = 2; defined = true; record = false; _ } ->
               true
           | _ -> false ->
        Eval.quote_signature
    | ( Term.EApp { Term.operand_raw = Term.VCall (i, _ :: _, Term.VDef (a, _)) }
        :: Term.EApp
             { Term.operand_raw = Term.VCall (j, _ :: _, Term.VDef (b, _)) }
        :: _,
        Term.VRigid
          (_, [ Term.EApp { Term.operand_raw = Term.VFlex (id, _ :: _) } ]) )
      when i = j && i >= 0
           && i < st.Term.scope.completed_globals
           && a = b && a >= 0
           && (Term.global st a).definition = Term.Axiom
           && st.call_inference = Term.Unique
           && st.faces.path < 0
           && (not (st.scope.reading_line || st.scope.reading_endpoint))
           && Term.meta_solved st id ->
        Eval.quote_let
    (* Cubical proofs are large once unfolded, and every equation that
       waits here would unfold them again. *)
    | _
      when st.Term.call_inference = Term.Lossy
           && st.faces.path >= 0
           && (not (st.scope.reading_line || st.scope.reading_endpoint))
           && st.operand_capture = None
           && not (Eval.rewriting_active st) ->
        Eval.quote_signature
    | _ -> Eval.quote
  in
  Rename.free_variables level (quote st level value)
