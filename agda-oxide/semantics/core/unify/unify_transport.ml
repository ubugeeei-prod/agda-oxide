module Faces = Unify_faces
module Snapshots = Unify_snapshots
module Spines = Unify_spines
module Trials = Unify_trials

(* Different equations in one retry pass may expose the same transport
   underneath separate read-only inspections. Keep no evidence from an
   earlier pass, including when the current pass leaves by exception. *)
let with_reads st (pass @ local) =
  let scope = st.Term.scope in
  let saved = scope.transport_reads in
  scope.transport_reads <- This [];
  match pass () with
  | () -> scope.transport_reads <- saved
  | exception error ->
      scope.transport_reads <- saved;
      raise error

let probe_budget = 8192
let admission = 8 * probe_budget
let capacity = 24
let short_window = 3
let capture_limit = 32
let compact_limit = 22

let same_context st entry =
  entry.Term.base_origin = st.Term.origin
  && entry.base_inversion = st.inversion_depth
  && entry.base_solved = st.solved
  && entry.base_epoch = st.retractions
  && entry.base_metas = st.meta_count
  && entry.base_pending == st.postponed

(* Match each new input to its own original graph without using solutions.
   Limit each search and also charge failed probes against the stored
   comparison. Solving entries fund at most half their original cost. *)
let seen st level left right entries =
  let start = st.Term.fuel in
  let rec find = function
    | [] -> false
    | entry :: rest ->
        let remaining = probe_budget - (start - st.fuel) in
        remaining > 0
        && ((entry.Term.base_budget > 0 && entry.base_level = level
           && same_context st entry
            && entry.base_bound <= st.max_depth - st.depth - 256
            &&
            let before = st.fuel in
            let limit = min remaining entry.base_budget in
            if
              Spines.matching_equations st limit entry.base_left
                entry.base_right left right
            then (
              Term.tick st;
              (* A new conversion resets the peak, even at a shallower depth. *)
              st.scope.depth_bound <-
                max st.scope.depth_bound (st.depth + entry.base_bound);
              true)
            else (
              entry.base_budget <- entry.base_budget - (before - st.fuel);
              false))
           || find rest)
  in
  find entries

(* A sibling can already reach most of the other field's graph. Count
   direct captures across both constructors once at admission, without
   forcing a field. Even a short environment can reference a large graph. *)
let rec count_cells room = function
  | [] -> room
  | _ :: rest -> if room = 0 then -1 else count_cells (room - 1) rest

let field_room room cell =
  if room < 0 then -1
  else
    match Eval.peek_operand cell with
    | Null | This (Term.VPending _) -> -1
    | This (Term.VLam (_, c) | Term.VPi (_, _, c)) ->
        count_cells room c.Term.env
    | This _ -> room

let window a b x y =
  let room = field_room (field_room capture_limit a) b in
  let room = field_room (field_room room x) y in
  if room < 0 then 0
  else if capture_limit - room > compact_limit then short_window
  else capacity

(* The whole table belongs to one retry context and size class. Drop
   it on either change so that a compact admission cannot extend the
   lifetime of a wide read. Hits leave the order alone. *)
let retain st limit = function
  | entry :: _ as entries
    when limit = entry.Term.base_window && same_context st entry ->
      List.take (limit - 1) entries
  | _ -> []

(* The two tables never share entries. A solving walk can only reuse a
   completed comparison of calls, constructors or rigid applications
   within this one equation.
   A retry still keeps its own transport inspections across equations. *)
let with_call_checks st (check @ local) =
  if
    not
      (st.Term.call_inference = Term.Lossy
      || (st.call_inference = Term.Unique && st.faces.path < 0))
  then check ()
  else
    let scope = st.scope in
    let saved = scope.call_checks in
    let delays = scope.delayed_trials in
    scope.delayed_trials <- [];
    scope.call_checks <- This [];
    let restore () =
      scope.delayed_trials <- delays;
      scope.call_checks <- saved
    in
    match check () with
    | () -> restore ()
    | exception error ->
        restore ();
        raise error

let completed st level left right limit =
  {
    Term.base_left = left;
    base_right = right;
    base_level = level;
    base_origin = st.Term.origin;
    base_inversion = st.inversion_depth;
    base_solved = st.solved;
    base_epoch = st.retractions;
    base_metas = st.meta_count;
    base_pending = st.postponed;
    base_bound = max 255 (st.scope.depth_bound - st.depth);
    base_window = limit;
    base_budget = probe_budget;
  }

(* A trial must roll back when one argument leaves a delay that neither
   retry rule can discharge. Keep these failures separate from evidence
   of equality. A hit returns control to ordinary image conversion. *)
let trial_window = 16
let trial_budget = 1024

let delayed st level id position left right =
  let start = st.Term.fuel in
  let rec find = function
    | [] -> false
    | trial :: rest ->
        let input = trial.Term.trial_input in
        let remaining = trial_budget - (start - st.fuel) in
        remaining > 0
        && (trial.trial_callee = id
            && trial.trial_position = position
            && trial.trial_depth = st.depth
            && input.base_level = level && same_context st input
            && trial.trial_arguments = Trials.observed_arguments st
            && Spines.matching_equations st remaining input.base_left
                 input.base_right left right
           || find rest)
  in
  find st.scope.delayed_trials

let trial_argument (engine : Spines.engine) st level id position before left
    right =
  let eligible () =
    st.Term.call_inference = Term.Lossy
    && st.retain_calls && st.faces.path < 0 && st.operand_capture = None
    && st.scope.opening_at >= 0
    && st.scope.call_checks <> Null
    && id >= 0
    && id < st.scope.completed_globals
    && st.scope.flexible_scrutinee = Null
    && not
         (st.scope.reading_line || st.scope.reading_endpoint
        || Eval.rewriting_active st)
  in
  match (left, right) with
  | Term.VCon (a, _ :: _ :: _ :: _), Term.VCon (b, _ :: _ :: _ :: _)
    when a = b && before == st.Term.postponed && eligible () ->
      if delayed st level id position left right then (
        Term.tick st;
        raise Term.Mismatch);
      let snapshot = Snapshots.take st in
      engine.unify_argument st Spines.Solve level left right;
      if
        st.postponed != before
        && Snapshots.cost st snapshot >= trial_budget
        && Snapshots.unsolved st snapshot
        && st.meta_count = snapshot.#Snapshots.metas
        && st.retractions = snapshot.#Snapshots.epoch
        && eligible ()
        && Trials.unrecoverable st level before
      then
        let input = completed st level left right trial_window in
        let trial =
          {
            Term.trial_input = { input with base_pending = before };
            trial_depth = st.depth;
            trial_arguments = Trials.observed_arguments st;
            trial_callee = id;
            trial_position = position;
          }
        in
        st.scope.delayed_trials <-
          trial :: List.take (trial_window - 1) st.scope.delayed_trials
  | _ -> engine.unify_argument st Spines.Solve level left right

let call_capacity = 8

let can_inspect st level =
  let scope = st.Term.scope in
  (st.call_inference = Term.Unique
  || level = 0
     && st.call_inference = Term.Lossy
     && scope.opening_at < st.solved)
  && st.faces.path < 0 && scope.opening_at >= 0 && (not scope.reading_line)
  && (not scope.reading_endpoint)
  && scope.flexible_scrutinee = Null
  && st.operand_capture = None
  && not (Eval.rewriting_active st)

(* A call beneath a binder can recur in several argument positions.
   Only one inspector owns these ordered pairs, so its replay request
   covers every visit. Never transfer a hit to another level or read. *)
let rec read_call st level left right = function
  | [] -> false
  | entry :: rest ->
      if
        entry.Term.base_level = level
        && entry.Term.base_left == left
        && entry.base_right == right && same_context st entry
        && entry.base_bound <= st.max_depth - st.depth - 256
      then (
        Term.tick st;
        st.scope.depth_bound <-
          max st.scope.depth_bound (st.depth + entry.base_bound);
        true)
      else read_call st level left right rest

(* After a solve the evaluator cannot reuse openings. Admit cheaper
   copies then, but require a full admission while openings are shared. *)
let copy_admission = 2 * probe_budget

let solving_admission st =
  if st.Term.call_inference = Term.Unique && st.scope.opening_at < st.solved
  then copy_admission
  else admission

(* A rigid application can repeat a whole argument tree at each level.
   Admit these subtrees earlier after a solve. Both spines must still
   match in order, and failed probes share the smaller allowance. *)
let minimum_cost st = function
  | Term.VRigid _ -> 2048
  | _ -> solving_admission st

let solving_pair st left right =
  match (left, right) with
  | Term.VRigid (i, _ :: _), Term.VRigid (j, _ :: _) ->
      i = j && left != right && st.Term.faces.path < 0
      && Unify_bodies.can_compare_copies st
  | Term.VCall (i, _ :: _, _), Term.VCall (j, _ :: _, _)
    when st.Term.call_inference = Term.Lossy ->
      i = j && Eval.can_reuse_opening st
      && (not st.scope.reading_endpoint)
      && st.scope.flexible_scrutinee = Null
  | Term.VCall (i, _ :: _, _), Term.VCall (j, _ :: _, _)
  | Term.VBlocked (i, _, _), Term.VBlocked (j, _, _)
  | Term.VCon (i, [ _; _ ]), Term.VCon (j, [ _; _ ]) ->
      i = j && left != right && st.faces.path < 0
      && (Unify_bodies.can_compare_copies st
         || Unify_bodies.can_project st
            && Eval.can_reuse_opening st
            && not st.scope.reading_endpoint)
  | _ -> false

(* The same inferred group can expose a costly comparison in several
   fields of one equation. Check both spines and both images. A change
   to a solution, a trial rollback or a delay must not be replayed. *)
let compare_calls st (mode @ local) level left right (perform @ local) =
  match (mode, st.Term.scope.call_checks, left, right) with
  (* An optional comparison of arguments can dwarf the comparison of the
     images. Return to the images at the next conversion boundary. *)
  | Spines.Inspect p, _, _, _ when st.fuel <= p.stop_at ->
      raise Spines.Replay_required
  | Spines.Inspect p, _, Term.VCall (i, _ :: _, _), Term.VCall (j, _ :: _, _)
    when i = j && left != right && can_inspect st level ->
      if not (read_call st level left right p.calls) then (
        let before = Snapshots.take st in
        perform ();
        if
          Snapshots.cost st before >= 1024
          && Snapshots.undisturbed st before
          && Snapshots.unsolved st before
          && can_inspect st level
        then
          p.calls <-
            completed st level left right call_capacity
            :: retain st call_capacity p.calls)
  | Spines.Solve, This entries, _, _ when solving_pair st left right ->
      if not (seen st level left right entries) then (
        let before = Snapshots.take st in
        perform ();
        if
          Snapshots.cost st before >= minimum_cost st left
          && Snapshots.undisturbed st before
          && Snapshots.unsolved st before
          && solving_pair st left right
        then
          match st.scope.call_checks with
          | Null -> ()
          | This current ->
              let entry = completed st level left right call_capacity in
              entry.base_budget <-
                min probe_budget (Snapshots.cost st before / 2);
              st.scope.call_checks <-
                This (entry :: retain st call_capacity current))
  | _ -> perform ()

(* Only a completed read independent of both solving and argument depth
   can discharge another inspection. Never transfer an earlier inspector's
   replay flag. Enclosing and nested reads keep their own requests. *)
let compare_base (engine : Spines.engine) st (mode @ local) level projections
    left right =
  match (mode, st.Term.scope.transport_reads, left, right) with
  | ( Spines.Inspect p,
      This entries,
      Term.VCon (i, [ a; b ]),
      Term.VCon (j, [ x; y ]) )
    when i = j && projections = 0 && (not p.replay)
         && st.call_inference = Term.Unique
         && Eval.can_reuse_opening st
         && (not st.scope.reading_endpoint)
         && st.scope.flexible_scrutinee = Null ->
      if not (seen st level left right entries) then (
        let before = Snapshots.take st in
        engine.unify st mode level left right;
        if
          Snapshots.cost st before >= admission
          && (not p.replay)
          && Snapshots.undisturbed st before
          && Eval.can_reuse_opening st
        then
          let limit = window a b x y in
          if limit > 0 then
            let entry = completed st level left right limit in
            match st.scope.transport_reads with
            | This current ->
                st.scope.transport_reads <-
                  This (entry :: retain st limit current)
            | Null -> ())
  | _ -> engine.unify st mode level left right

(* Preserve the order of [unify_spine], including its projection checks.
   Recheck the universe, family and face before consulting a base read.
   The family can still be discharged by syntactic equality. *)
let rec compare (engine : Spines.engine) st (mode @ local) level projections
    left right =
  match (Eval.observed_spine st left, Eval.observed_spine st right) with
  | Term.EProj (i, _) :: ls, Term.EProj (j, _) :: rs when i = j ->
      compare engine st mode level (projections + 1) ls rs
  | ( [
        Term.EApp base;
        Term.EApp face;
        Term.EApp { Term.operand_raw = Term.VLam (x, l) as family };
        Term.EApp u;
      ],
      [
        Term.EApp base';
        Term.EApp face';
        Term.EApp { Term.operand_raw = Term.VLam (y, r) as family' };
        Term.EApp u';
      ] ) ->
      let base = Eval.force_operand st base in
      let face = Eval.force_operand st face in
      let u = Eval.force_operand st u in
      let base' = Eval.force_operand st base' in
      let face' = Eval.force_operand st face' in
      let u' = Eval.force_operand st u' in
      engine.unify st mode level u u';
      if
        not
          (family == family'
          || (not (x.Term.irrelevant || y.Term.irrelevant))
             && x.erased = y.erased && x.flat = y.flat
             && x.visibility = y.visibility
             && st.Term.depth < st.max_depth
             && Faces.same_transport_line st level ~nested:(projections >= 2) l
                  r)
      then engine.unify st mode level family family';
      engine.unify st mode level face face';
      compare_base engine st mode level projections base base'
  | _ -> engine.unify_spine st mode level left right
