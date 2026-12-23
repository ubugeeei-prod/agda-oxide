(* Whether a value can reach a member of the group being checked, without
   expanding it. A walk reads the raw value and the solutions in it, and gives
   up early where reading it back is the cheaper way to an exact answer. *)

module Visited = Shared_visits

(* How long a walk may go on. *)
type scan =
  | Shape  (** a small probe *)
  | Clause  (** the whole clause, at a charge *)
  | Instances of int ref
      (** shared by the solutions of a clause; charged like it at first *)
  | Retained of int ref  (** shared by the retained calls of a clause *)

let scan_limit = 1 lsl 16
let clause_limit = 1 lsl 23
let retained_scan () = Retained (ref scan_limit)
let instance_scan () = Instances (ref scan_limit)

(* Whether a shared scan has nothing left. *)
let is_spent = function
  | Retained left -> !left <= 0
  | Instances left -> !left < -clause_limit
  | Shape | Clause -> false

(* [Inspect] carries the solutions proved independent of the group
   before the first possible reference or the scan limit. *)
type reachability = Earlier | Inspect of int list

let needs_inspection = function Earlier -> false | Inspect _ -> true
let max_solutions = 256

type walk = {
  core : Term.t;
  first_member : int;
  projection : int -> bool;
      (** whether a later definition only projects an argument *)
  scan : scan;
  remaining : int ref;  (** nodes left before the scan charges or stops *)
  applications : Visited.t;
  mutable solutions_left : int;
  mutable independent : int list;
      (** the solutions read to the end, latest first *)
}

(* The walk met a possible call or ran out. *)
exception Possible

(* Count a node. *)
let step walk =
  let remaining = walk.remaining in
  decr remaining;
  if !remaining < 0 then (
    (match walk.scan with
    | Clause -> ()
    | Instances _ when !remaining >= -clause_limit -> ()
    | _ -> raise Possible);
    (* After the initial blocks of 128 raw nodes, charge a step for
       every eight visits instead of switching to full readback.
       The application probes pay separately for each lookup. *)
    let mask = if !remaining < -clause_limit then 7 else 127 in
    if !remaining land mask = mask then Term.tick walk.core)

(* Only a retained scan counts the leaves of a value. *)
let leaf walk = match walk.scan with Retained _ -> step walk | _ -> ()
let may_be_member walk id = id >= walk.first_member && not (walk.projection id)

let rec value walk = function
  | Term.VRigid (_, spine) ->
      leaf walk;
      elims walk spine
  (* A solution can keep the variables that it was built from. *)
  | Term.VFlex (meta, spine) ->
      leaf walk;
      solution walk meta;
      elims walk spine
  | Term.VDef (id, spine)
  | Term.VField_transport (id, spine)
  | Term.VBlocked (id, spine, _)
  | Term.VCall (id, spine, _)
  | Term.VPending { Term.callee = id; arguments = spine; _ } ->
      (* A local field alias can occur inside the inferred value too.
         Its arguments still belong to this scan. *)
      if may_be_member walk id then (
        leaf walk;
        raise Possible);
      step walk;
      elims walk spine
  | Term.VCon (_, fields) ->
      step walk;
      Eval.iter_values walk.core (value walk) fields
  | Term.VLam (binder, body) ->
      step walk;
      annotations walk binder;
      closure walk body
  | Term.VPi (binder, domain, codomain) ->
      step walk;
      annotations walk binder;
      value walk domain;
      closure walk codomain
  | Term.VSort
      (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
      leaf walk;
      value walk level
  | Term.VLevel (_, atoms) ->
      leaf walk;
      List.iter (fun (atom, _) -> value walk atom) atoms
  | Term.VSort
      ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
      | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe )
  | Term.VLit _ ->
      leaf walk

and operand walk cell = value walk (Eval.force_operand walk.core cell)

and elims walk spine =
  List.iter
    (function Term.EApp cell -> operand walk cell | Term.EProj _ -> leaf walk)
    spine

and closure walk { Term.env; body } =
  List.iter (operand walk) env;
  syntax walk body

and annotations walk (binder : Term.binder) =
  Option.iter (syntax walk) binder.tactic;
  match binder.transport_levels with
  | Term.Open_levels (source, target) ->
      syntax walk source;
      syntax walk target
  | Term.Unknown_levels | Term.Closed_levels _ -> ()

(* The walk reads each solution once. *)
and solution walk meta =
  match walk.core.metas.(meta).solution with
  | None -> raise Possible
  | Some solved ->
      if not (List.mem meta walk.independent) then (
        if walk.solutions_left = 0 then raise Possible;
        (* Reserve capacity on entry, including for nested solutions.
           Only publish the id after checking its entire image. *)
        walk.solutions_left <- walk.solutions_left - 1;
        value walk solved;
        walk.independent <- meta :: walk.independent)

and syntax walk term =
  step walk;
  match term with
  | Term.Def id -> if may_be_member walk id then raise Possible
  | Term.Meta meta -> solution walk meta
  | Term.Var _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      ()
  | Term.Lam (binder, body) ->
      annotations walk binder;
      syntax walk body
  | Term.Pi (binder, domain, body) ->
      annotations walk binder;
      syntax walk domain;
      syntax walk body
  (* No substitution takes place here. The same syntax has the same
     references in every closure, whose environment we scan separately.
     A possible member aborts the walk before the visit is published. *)
  | Term.App (fn, argument) when !(walk.remaining) < 0 ->
      Visited.visit walk.core walk.applications term ~hit:() (fun () ->
          prefix walk fn;
          syntax walk argument)
      [@nontail]
  | Term.App (fn, argument) ->
      syntax walk fn;
      syntax walk argument
  | Term.Proj (record, _, _) -> syntax walk record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      syntax walk level

(* Probe the complete application once. Its left prefixes have the same
   head and compete for the same slots on long spines. Charge every
   prefix and let each argument start its own ordinary syntax walk. *)
and prefix walk = function
  | Term.App (fn, argument) ->
      step walk;
      prefix walk fn;
      syntax walk argument
  | head -> syntax walk head

(* Whether what [read] walks can reach a definition at or after the first
   member, or an unsolved metavariable. A definition completed before the
   group's first id only mentions earlier ids, so it cannot unfold to a
   possible call; evaluation rules only add those definitions and the
   arguments they are given. Later definitions count as possible calls unless
   the caller proves they only project an argument. Every unsolved
   metavariable remains a possible call. Shape probes stop at the small limit.
   During component discovery, charge the rest of a large clause to the
   checker rather than immediately reading back every solution. *)
let references ?(projection = fun _ -> false) scan core first_member
    (read @ local) =
  let walk =
    {
      core;
      first_member;
      projection;
      scan;
      remaining =
        (match scan with
        | Retained left | Instances left -> left
        | Shape | Clause -> ref scan_limit);
      applications = Visited.create ();
      solutions_left = max_solutions;
      independent = [];
    }
  in
  match read walk with
  | () -> Earlier
  | exception Possible -> Inspect walk.independent

let may_reach_member ?(mode = Shape) ?projection core first_member env term =
  needs_inspection
    (references ?projection mode core first_member (fun walk ->
         closure walk { Term.env; body = term }))

(* An ordinary solved argument may contain a large proof. Use the same
   bounded syntax scan as for instance solutions. Any later reference,
   flexible head or incomplete scan still requires full readback. *)
let earlier_application (core : Term.t) first_member env term =
  match term with
  | Term.App _
    when core.call_inference = Term.Unique
         && core.faces.path < 0
         && core.scope.completed_globals > 0
         && core.operand_capture = None
         && not (Eval.rewriting_active core) ->
      let boundary = min first_member core.scope.completed_globals in
      not (may_reach_member ~mode:(instance_scan ()) core boundary env term)
  | _ -> false

(* An inferred argument can contain an entire proof under a lambda, next
   to a single call of interest. Check each subvalue before opening it.
   A negative raw scan prunes only that subvalue. Keep flexible heads
   conservative and let the caller fall back to quotation. *)
let readback_calls ?projection ?(mode = Clause) core first_member possible size
    inspected =
  let query = Eval.Readback.Calls possible in
  let rec visit level inspected =
    is_spent mode
    || needs_inspection
         (references ?projection mode core first_member (fun walk ->
              value walk inspected))
       && (is_spent mode
          || Eval.readback_occurs core query visit level inspected)
  in
  visit size inspected
