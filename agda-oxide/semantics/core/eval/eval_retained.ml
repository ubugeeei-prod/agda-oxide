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
