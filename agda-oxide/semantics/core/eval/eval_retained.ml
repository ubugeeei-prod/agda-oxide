module Calls = Eval_limits.Calls

(* Lossy checking of one declaration evaluates the same expensive call
   in many separate reductions, between which assignments end each
   reduction's own table. Agda shares such a call as an unevaluated
   term. Keep the completed results costing at least [minimum_cost]
   steps until the declaration ends or a retraction makes them stale.
   Decision 2331. *)
let minimum_cost = 16_384
let least_buckets = 128
let most_buckets = 2048
let ways = 4

(* Nested calls of a retained one are saved first. Give each callee
   its own bucket where possible so they rarely evict their caller. *)
let[@inline] start table id =
  id lxor (id lsr 7) land ((Array.length table / ways) - 1) * ways

(* The nodes of each argument that a key reads. *)
let hashed_nodes = 64

(* One function can occur with thousands of arguments. The key only selects
   candidates, which are then compared. *)
let argument_key id arguments =
  List.fold_left
    (fun hash argument ->
      (hash * 1_000_003)
      + Hashtbl.hash_param hashed_nodes (2 * hashed_nodes) argument)
    id arguments
  land max_int

(* Cubical structures apply a few functions to many arguments. Elsewhere the
   callee alone selects the bucket, which costs nothing to compute. *)
let[@inline] keyed_by_arguments st =
  st.Term.call_inference = Term.Lossy && st.faces.path >= 0

let[@inline] key st id arguments =
  if keyed_by_arguments st then argument_key id arguments else id

let find st id arguments =
  let table = st.Term.scope.retained in
  if st.scope.retained_at <> st.retractions then Null
  else
    let first = start table (key st id arguments) in
    match Calls.search_at st table first ways id arguments with
    | This value ->
        Term.tick st;
        This value
    | Null -> Null

(* Each new bucket takes entries of one old bucket, in their order. [key]
   gives the bucket of an entry. An entry whose bucket is full is dropped. *)
let grow (key @ local) table =
  let larger = Array.make (4 * Array.length table) Null in
  let rec place slot stop entry =
    if slot < stop then
      match larger.(slot) with
      | Null -> larger.(slot) <- This entry
      | This _ -> place (slot + 1) stop entry
  in
  for slot = 0 to Array.length table - 1 do
    match table.(slot) with
    | Null -> ()
    | This entry ->
        let first = start larger (key entry) in
        place first (first + ways) entry
  done;
  larger

(* A retraction empties the table. Start small and make room only when
   distinct callees meet, so frequent retractions stay cheap. *)
let rec reserve table id =
  match table.(start table id + ways - 1) with
  | This entry
    when entry.Term.callee <> id && Array.length table < most_buckets * ways ->
      reserve (grow (fun entry -> entry.Term.callee) table) id
  | _ -> table

let most_keyed_buckets = 32_768

(* The same for a table whose buckets the arguments choose. *)
let rec reserve_keyed table hash =
  match table.(start table hash + ways - 1) with
  | This _ when Array.length table < most_keyed_buckets * ways ->
      let entry_key entry = argument_key entry.Term.callee entry.inputs in
      reserve_keyed (grow entry_key table) hash
  | _ -> table

(* Empty both tables when they belong to an earlier retraction count. *)
let refresh st epoch =
  let scope = st.Term.scope in
  if scope.retained_at <> epoch then (
    scope.retained <- [||];
    scope.line_calls <- [||];
    scope.retained_at <- epoch)

(* [epoch] is the retraction count when the evaluation started. *)
let save st ~epoch id arguments value =
  let scope = st.Term.scope in
  if epoch = st.retractions then (
    refresh st epoch;
    if Array.length scope.retained = 0 then
      scope.retained <- Array.make (least_buckets * ways) Null;
    let key = key st id arguments in
    let table =
      if keyed_by_arguments st then reserve_keyed scope.retained key
      else reserve scope.retained key
    in
    scope.retained <- table;
    Calls.insert_at st table (start table key) ways id arguments value)

(* Reading back a transport line evaluates calls without their names, so its
   results cannot be exchanged with those above. They can be shared among
   themselves: a line opens the same structure once for every field that it
   moves. *)
module Lines = struct
  let minimum_cost = 32

  let find st id arguments =
    let scope = st.Term.scope in
    let table = scope.line_calls in
    if Array.length table = 0 || scope.retained_at <> st.retractions then Null
    else
      let first = start table (argument_key id arguments) in
      match Calls.search_at st table first ways id arguments with
      | This value ->
          Term.tick st;
          This value
      | Null -> Null

  let save st ~epoch id arguments value =
    let scope = st.Term.scope in
    if epoch = st.retractions then (
      refresh st epoch;
      if Array.length scope.line_calls = 0 then
        scope.line_calls <- Array.make (least_buckets * ways) Null;
      let key = argument_key id arguments in
      let table = reserve_keyed scope.line_calls key in
      scope.line_calls <- table;
      Calls.insert_at st table (start table key) ways id arguments value)
end

(* A definition without arguments has one value while its tree stands.
   Reading it again would build an equal graph that shares nothing with the
   first, so a chain of definitions that each use the last one twice would
   turn into a tree. Keep the newest value of each bucket. *)
module Constants = struct
  let buckets = 128

  (* The termination check evaluates without retaining calls, between
     declarations that retain them. In the table that outlives a declaration
     each mode has its own buckets, so neither replaces the values of the
     other. *)
  let[@inline] bucket st ~kept id =
    if kept then
      ((2 * id) + Bool.to_int st.Term.retain_calls) land ((2 * buckets) - 1)
    else id land (buckets - 1)

  let shares st id =
    id < st.Term.scope.completed_globals
    && st.operand_capture = None
    && (not st.scope.reading_line)
    && (not st.scope.reading_endpoint)
    && (match st.call_inference with
       | Term.Unique | Term.Lossy -> true
       | Term.Marked _ -> false)
    && not (Eval_operands.rewriting_active st)

  let matching st table ~kept id tree =
    match table.(bucket st ~kept id) with
    | This read
      when read.Term.constant_id = id && read.constant_tree == tree
           && (kept || read.constant_epoch = st.Term.retractions)
           && read.constant_inference = st.Term.call_inference
           && read.constant_retains = st.retain_calls ->
        This read.constant_value
    | _ -> Null

  let find st id tree =
    let scope = st.Term.scope in
    let recent =
      if Array.length scope.constants = 0 then Null
      else matching st scope.constants ~kept:false id tree
    in
    match recent with
    | This _ -> recent
    | Null when Array.length scope.kept_constants = 0 -> Null
    | Null -> matching st scope.kept_constants ~kept:true id tree

  let large = 256

  (* What is left of [nodes] after counting the applications in [value] as a
     tree. Only finished cells are read, and the count stops at zero. *)
  let rec uncounted nodes = function
    | Term.VDef (_, spine) -> uncounted_spine (nodes - 1) spine
    | Term.VCon (_, fields) -> uncounted_fields (nodes - 1) fields
    | _ -> nodes - 1

  and uncounted_spine nodes = function
    | Term.EApp argument :: rest when nodes > 0 ->
        uncounted_spine (uncounted nodes argument.Term.operand_raw) rest
    | _ -> nodes

  and uncounted_fields nodes = function
    | field :: rest when nodes > 0 ->
        uncounted_fields (uncounted nodes field.Term.operand_raw) rest
    | _ -> nodes

  let rec take n = function
    | x :: rest when n > 0 -> x :: take (n - 1) rest
    | _ -> []

  (* The name of a large constant whose value is this very object. A solution
     that names it stays small and evaluates to the same object, where a copy
     grows with the value written out. *)
  let find_name st constants value =
    let rec find = function
      | [] -> Null
      | read :: rest ->
          if read.Term.constant_value == value then This read.constant_id
          else find rest
    in
    if shares st (-1) then find constants else Null

  let any_name st =
    match st.Term.scope with
    | { large_constants = []; large_constructions = []; _ } -> false
    | _ -> true

  let[@inline always] name st value =
    match value with
    | Term.VDef (_, _ :: _) -> (
        match st.Term.scope.large_constants with
        | [] -> Null
        | constants -> find_name st constants value)
    | Term.VCon (_, _ :: _) -> (
        match st.Term.scope.large_constructions with
        | [] -> Null
        | constants -> find_name st constants value)
    | _ -> Null

  (* A name stays with the mode that read it first. The other mode reads whole
     chains again and would push the names in use out of the list. So would
     the terms of a chain of types if they shared the list of the types. *)
  let remember_name st (read : Term.constant_read) =
    let scope = st.Term.scope in
    match
      scope.kept_constants.(bucket st ~kept:true read.constant_id lxor 1)
    with
    | This known when known.constant_id = read.constant_id -> ()
    | _ -> (
        match read.constant_value with
        | Term.VCon _ ->
            scope.large_constructions <-
              read :: take 15 scope.large_constructions
        | _ -> scope.large_constants <- read :: take 15 scope.large_constants)

  (* [epoch] is the retraction count when the evaluation started. *)
  let save st ~epoch id tree value =
    let scope = st.Term.scope in
    if epoch = st.retractions then (
      if Array.length scope.constants = 0 then
        scope.constants <- Array.make buckets Null;
      let read =
        {
          Term.constant_id = id;
          constant_tree = tree;
          constant_epoch = epoch;
          constant_completed = scope.completed_globals;
          constant_inference = st.call_inference;
          constant_retains = st.retain_calls;
          constant_value = value;
        }
      in
      scope.constants.(bucket st ~kept:false id) <- This read;
      (* A trial may take back the solutions this value went through. *)
      if st.solution_trail = None && uncounted large value <= 0 then (
        if Array.length scope.kept_constants = 0 then
          scope.kept_constants <- Array.make (2 * buckets) Null;
        scope.kept_constants.(bucket st ~kept:true id) <- This read;
        remember_name st read))
end

(* A solved instance can be a constant function returning a checked
   dictionary. Keep its closed name just as for a direct call. Any
   extra argument, projection or other body requires normal readback. *)
let completed_solution st meta spine =
  let done_ id =
    if
      id >= 0
      && id < st.Term.scope.completed_globals
      && not (Term.global st id).sealed
    then (
      Term.tick st;
      This id)
    else Null
  in
  let rec unwrap fuel term spine =
    match (term, spine) with
    | Term.Def id, [] -> done_ id
    | Term.Lam (_, inner), Term.EApp _ :: tail when fuel > 0 ->
        unwrap (fuel - 1) inner tail
    | _ -> Null
  in
  match (st.metas.(meta).solution, spine) with
  | Some (Term.VLam (_, { body; env = [] })), Term.EApp _ :: tail ->
      unwrap 31 body tail
  | Some (Term.VCall (id, [], _)), [] -> done_ id
  | _ -> Null
