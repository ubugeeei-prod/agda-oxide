(* Whether an occurrence at this position must have a run-time value. An
   undetermined position may turn out to be erased. *)
type position = Strong | Weak | Undetermined

(* A lambda may be checked at several expected types. Only opening
   the body at the same rigid level is independent of those types. *)
type opening = {
  closure : Term.closure;
  opened_at : int;
  depth_bound : int;
  body : Term.value;
}

(* The openings of one read of the fixed solution store. The table stays
   empty until an opening is worth keeping. *)
type openings = opening or_null array ref

let opening_buckets = 256

(* Reopening a binder can rebuild a prefix of bare variables. Require the
   same code, every rigid level and the identical remainder of the
   environment. *)
let same_captures (saved : Term.closure) (closure : Term.closure) =
  saved.body == closure.body
  && Eval.Recent.same_variables 24 saved.env closure.env

let open_body ?(sharing = false) (core : Term.t) (openings : openings) level
    closure =
  let compute () = Eval.instantiate core closure (Term.VRigid (level, [])) in
  if core.operand_capture <> None || Eval.rewriting_active core then compute ()
  else
    let bucket () =
      (Hashtbl.hash_param 32 32 closure lxor level land (opening_buckets - 1))
      lsl 3
    in
    let rec find slot limit =
      if slot = limit then Null
      else
        match !openings.(slot) with
        | Null -> Null
        | This saved ->
            if
              saved.opened_at = level
              && (saved.closure == closure
                 || (sharing && same_captures saved.closure closure))
              && saved.depth_bound <= core.max_depth - core.depth - 256
            then (
              Term.tick core;
              core.scope.depth_bound <-
                max core.scope.depth_bound (core.depth + saved.depth_bound);
              This saved.body)
            else find (slot + 1) limit
    in
    let first = if Array.length !openings = 0 then -1 else bucket () in
    match if first < 0 then Null else find first (first + 8) with
    | This body -> body
    | Null ->
        let before = core.fuel in
        let body = compute () in
        let cost = before - core.fuel in
        if cost >= 256 || (sharing && cost > 0) then (
          let first =
            if first >= 0 then first
            else (
              openings := Array.make (8 * opening_buckets) Null;
              bucket ())
          in
          let depth_bound = max 255 (core.scope.depth_bound - core.depth) in
          Array.blit !openings first !openings (first + 1) 7;
          !openings.(first) <-
            This { closure; opened_at = level; depth_bound; body });
        body

(* A completed visit only consults a local slot for its quantity and
   type. Compare the short suffix containing every such read. *)
let same_scope (a : Context.t) (b : Context.t) slot =
  let rec same i =
    i = a.level
    || (Context.slot_binder a i).Term.erased
       = (Context.slot_binder b i).Term.erased
       && Context.slot_type a i == Context.slot_type b i
       && same (i + 1)
  in
  a == b
  || a.level = b.level
     && (slot = max_int
        || (slot >= 0 && slot < a.level && a.level - slot <= 8 && same slot))

(* A completed visit of a shared part of the solution. [lowest] is the
   lowest local slot it read, or [max_int]. *)
type visit = {
  scope : Context.t;
  position : position;
  target : Term.value option;
  value : Term.value;
  lowest : int;
}

(* The table is allocated by the first [bucket]. *)
type visits = visit or_null array ref

let visit_slots = 8192

(* Deeply nested uses of the same constructor collide on short
   prefixes. Once a walk is large, probe up to sixteen adjacent
   slots in the same table. Every hit still checks the full key. *)
let wide_width = 16

let bucket (visits : visits) ~wide value =
  if Array.length !visits = 0 then visits := Array.make visit_slots Null;
  if wide then
    Hashtbl.hash_param 32 32 value
    land ((visit_slots / wide_width) - 1)
    * wide_width
  else Hashtbl.hash value land (visit_slots - 1)

(* The lowest slot read by an equal visit in the bucket, or -1. *)
let find (visits : visits) bucket ~wide scope position target value =
  let limit = if wide then bucket + wide_width else bucket + 1 in
  let rec search slot =
    match !visits.(slot) with
    | This saved
      when saved.value == value && saved.position = position
           && same_scope saved.scope scope saved.lowest
           && Option.equal ( == ) saved.target target ->
        saved.lowest
    | _ when slot + 1 < limit -> search (slot + 1)
    | _ -> -1
  in
  search bucket

(* A full bucket evicts its oldest entry. Reserve half of each wide bucket
   for costly subgraphs. A stream of leaves must not evict their completed
   parents. *)
let add (visits : visits) bucket ~wide ~costly visit =
  let half = wide_width / 2 in
  let first = if wide && not costly then bucket + half else bucket in
  if wide then
    for slot = first + half - 1 downto first + 1 do
      !visits.(slot) <- !visits.(slot - 1)
    done;
  !visits.(first) <- This visit
