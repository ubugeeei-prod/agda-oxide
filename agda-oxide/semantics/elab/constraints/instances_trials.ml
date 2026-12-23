module Blockers = Instances_blockers
module Conflicts = Instances_conflicts
module Levels = Instances_levels
module Ranking = Instances_ranking
module Records = Instances_records
module Witness = Instances_witness

(* The initial level join of a class can wait for the parameters of
   a later argument. Once those parameters have been solved, retry only
   this candidate's equations. When generalization has already bound
   the goal, an unresolved trial would be discarded by [choose]. *)
let settle_bound_trial st before =
  let[@tail_mod_cons] rec added equations =
    if equations == before then []
    else
      match equations with
      | q :: rest ->
          Term.tick st;
          q :: added rest
      | [] -> raise Term.Mismatch
  in
  if before <> [] then st.Term.postponed <- added st.postponed;
  match Unify.retry st with
  | None when st.postponed = [] -> st.postponed <- before
  | _ -> raise Term.Mismatch

(* Waking older equations can make a trial's own constraints reflexive.
   Retry them in isolation. Mark the trial settled only if replay needs
   no further assignments, preserving overlap blockers on failure. *)
let discard_settled st before =
  let solved = st.Term.solved and count = st.meta_count in
  try
    Unify.undo_on_error st (fun () ->
        settle_bound_trial st before;
        if st.solved <> solved || st.meta_count <> count then
          raise Term.Mismatch)
  with Term.Mismatch -> ()

(* How a candidate is compared with the goal. *)
type comparison = {
  (* Return the solution that the candidate would give. *)
  capture : bool;
  (* Replay the trial's own constraints once older equations wake. *)
  retry : bool;
  (* Consult the candidate's registered keys first. *)
  lookup : bool;
  (* The goal's generalizable variables are bound: nothing may wait. *)
  bound : bool;
  (* The goal leaves an argument of its class open. *)
  specialize : bool;
  (* Whether the candidates may be ranked while a carrier's level waits. *)
  rankable : bool ref option;
  (* The dependencies of the goal that no candidate may constrain. *)
  independent : Witness.overlap_goal option;
  (* Examine the candidate's instance arguments. *)
  arguments : (Term.binder * Term.value * Term.value) list -> unit;
}

(* A single candidate, unless the caller knows more. *)
let comparison () =
  {
    capture = true;
    retry = false;
    lookup = true;
    bound = false;
    specialize = false;
    rankable = None;
    independent = None;
    arguments = ignore;
  }

let has_registered_conflict e candidate result goal =
  let core = e.Session.core in
  candidate.Instances_candidates.candidate_global <> None
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && Conflicts.carrier_conflict core result goal

(* Wake only older equations blocked on a solution from this
   comparison. They can fix a path family needed by the trial. *)
let wake_older e { retry; bound; _ } ~first before = function
  | Some { Blockers.equations = []; constructors = [] } -> ()
  | Some blocked ->
      let core = e.Session.core in
      if blocked.equations <> [] then (
        let awake = Blockers.awake e blocked.equations in
        let prior = core.solved in
        Unify.wake ~awake core;
        if
          retry && core.solved <> prior && core.postponed != before
          && (not bound)
          && Options.cubical e.options <> `None
        then discard_settled core before);
      Instances_constructors.reject_incompatible e blocked.constructors
  | None ->
      let older (id, _) =
        Term.tick e.Session.core;
        id < first
      in
      if List.exists older (Option.get e.core.solution_trail) then
        raise Blockers.Need_blockers

(* A carrier level can already be reflexive after matching the
   family itself, without waking any older equations. *)
let discard_reflexive_level core candidate level before =
  match core.Term.postponed with
  | equation :: tail when tail == before && not equation.guarded -> (
      match (Eval.force core equation.left, Eval.force core equation.right) with
      | Term.VRigid (i, []), Term.VRigid (j, [])
        when i = j && Instances_candidates.overlapping candidate ->
          discard_settled core before
      | Term.VLevel _, Term.VLevel _ when equation.level = level ->
          discard_settled core before
      | _ -> ())
  | _ -> ()

(* The body of one trial. It returns the solution that the candidate would
   give, when that is wanted and mentions nothing made here. *)
let compare_candidate e ctx how ~first ~blocked candidate goal =
  let core = e.Session.core in
  let levels = ref [] and records = ref [] in
  let fresh binder domain =
    let argument = Context.fresh_meta core ctx in
    (if how.bound && binder.Term.visibility = Term.Implicit then
       match domain with
       | Term.VSort (Term.VUniverse (Term.VFlex (meta, _) as level))
         when meta >= first ->
           levels := (argument, level) :: !levels
       | _ -> ());
    argument
  in
  let fresh = Records.track ~bound:how.bound records fresh in
  let term, result, instances =
    Instances_candidates.instantiate e ctx ~fresh candidate
  in
  let before = core.postponed and solved = core.solved in
  if how.lookup && has_registered_conflict e candidate result goal then
    raise Term.Mismatch;
  (* Match the same checked types as [Session.unify] on commit.
     A pointwise definition of a relation may need the class
     telescope to compare it with a partial application by eta. *)
  Unify.equate_types core
    ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
    ctx.Context.level result goal;
  if core.postponed != before then
    Conflicts.reject_escaping_index e ctx first before;
  Records.complete_records e ctx before !records (Unify.equate core ctx.level);
  if core.postponed != before then
    Witness.restrict_overlap core before how.independent;
  let settle = how.bound && core.solved <> solved in
  if settle && !levels <> [] && not (Options.cumulativity e.options) then
    List.iter (Levels.infer_carrier_level e ctx) !levels;
  wake_older e how ~first before blocked;
  if settle && core.postponed != before then settle_bound_trial core before;
  how.arguments instances;
  if Option.is_some how.rankable then
    discard_reflexive_level core candidate ctx.level before;
  (match how.rankable with
  | Some rankable when !rankable && core.postponed != before ->
      rankable := Ranking.carrier_join e ~first ctx.level before result goal
  | _ -> ());
  if how.capture then
    Witness.capture e ctx ~specialize:how.specialize ~first term goal
  else None

(* Compare a candidate with the goal, undoing every change. A candidate that
   fits also returns the solution it would give, unless that still mentions a
   metavariable the comparison made. *)
let check ?blocked how e ctx candidate goal =
  let blocked =
    match blocked with
    | Some blocked -> blocked
    | None -> Blockers.pending_blockers e
  in
  let first = Term.meta_count e.Session.core in
  let solution = ref None in
  let attempt () =
    Unify.trial ~commit:false e.core (fun () ->
        solution :=
          compare_candidate e ctx how ~first ~blocked:!blocked candidate goal)
  in
  let trial =
    try attempt ()
    with Blockers.Need_blockers ->
      blocked := Some (Blockers.blockers e);
      attempt ()
  in
  (trial, !solution)

(* A comparison can fix the index before another class argument blocks.
   Require every surviving trial to expose the same nullary constructor.
   Only its identifier survives rollback, never the evidence itself. *)
let common_constructor (e : Session.state) ctx goal index candidates =
  let blocked = Blockers.pending_blockers e and common = ref None in
  let agrees candidate =
    let observed = ref None in
    let arguments _ =
      match Eval.force e.core index with
      | Term.VCon (id, []) -> observed := Some id
      | _ -> ()
    in
    match
      fst
        (check ~blocked { (comparison ()) with arguments } e ctx candidate goal)
    with
    | Unify.Different -> true
    | Unify.Waits | Unify.Fits -> (
        match (!observed, !common) with
        | None, _ -> false
        | Some _, None ->
            common := !observed;
            true
        | Some id, Some first -> first = id)
  in
  List.for_all agrees candidates
  &&
  match !common with
  | Some id -> Unify.try_equate e.core ctx.level index (Term.VCon (id, []))
  | None -> false

let fits e ctx candidate goal =
  fst (check { (comparison ()) with lookup = false } e ctx candidate goal)
