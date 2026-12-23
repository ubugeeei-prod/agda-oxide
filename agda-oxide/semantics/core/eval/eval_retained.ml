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

let find st id arguments =
  let table = st.Term.scope.retained in
  if st.scope.retained_at <> st.retractions then Null
  else
    match Calls.search_at st table (start table id) ways id arguments with
    | This value ->
        Term.tick st;
        This value
    | Null -> Null

(* Each new bucket takes entries of one old bucket, in their order. *)
let grow table =
  let larger = Array.make (4 * Array.length table) Null in
  let rec place slot entry =
    match larger.(slot) with
    | Null -> larger.(slot) <- This entry
    | This _ -> place (slot + 1) entry
  in
  let move = function
    | Null -> ()
    | This entry -> place (start larger entry.Term.callee) entry
  in
  Array.iter move table;
  larger

(* A retraction empties the table. Start small and make room only when
   distinct callees meet, so frequent retractions stay cheap. *)
let rec reserve table id =
  match table.(start table id + ways - 1) with
  | This entry
    when entry.Term.callee <> id && Array.length table < most_buckets * ways ->
      reserve (grow table) id
  | _ -> table

(* [epoch] is the retraction count when the evaluation started. *)
let save st ~epoch id arguments value =
  let scope = st.Term.scope in
  if epoch = st.retractions then (
    if scope.retained_at <> epoch || Array.length scope.retained = 0 then (
      scope.retained <- Array.make (least_buckets * ways) Null;
      scope.retained_at <- epoch);
    let table = reserve scope.retained id in
    scope.retained <- table;
    Calls.insert_at st table (start table id) ways id arguments value)

(* A definition without arguments has one value while its tree stands.
   Reading it again would build an equal graph that shares nothing with the
   first, so a chain of definitions that each use the last one twice would
   turn into a tree. Keep the newest value of each bucket. *)
module Constants = struct
  let buckets = 128

  let shares st id =
    id < st.Term.scope.completed_globals
    && st.operand_capture = None
    && (not st.scope.reading_line)
    && (not st.scope.reading_endpoint)
    && (match st.call_inference with
       | Term.Unique | Term.Lossy -> true
       | Term.Marked _ -> false)
    && not (Eval_operands.rewriting_active st)

  let find st id tree =
    let scope = st.Term.scope in
    if scope.constants_at <> st.retractions then Null
    else
      match scope.constants.(id land (buckets - 1)) with
      | This read
        when read.Term.constant_id = id && read.constant_tree == tree
             && read.constant_inference = st.call_inference
             && read.constant_retains = st.retain_calls ->
          This read.constant_value
      | _ -> Null

  (* [epoch] is the retraction count when the evaluation started. *)
  let save st ~epoch id tree value =
    let scope = st.Term.scope in
    if epoch = st.retractions then (
      if scope.constants_at <> epoch then (
        scope.constants <- Array.make buckets Null;
        scope.constants_at <- epoch);
      scope.constants.(id land (buckets - 1)) <-
        This
          {
            Term.constant_id = id;
            constant_tree = tree;
            constant_inference = st.call_inference;
            constant_retains = st.retain_calls;
            constant_value = value;
          })
end
