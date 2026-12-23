(* Whether a value can reach a member of the group being checked, without
   expanding it. A walk reads the raw value and the solutions in it, and gives
   up early where reading it back is the cheaper way to an exact answer. *)

module Visited = Shared_visits

(* A single second pass through a clause. Track only complete solutions
   and definitions. The caller discards this state on any uncertainty. *)
type local_scan = {
  mutable definitions : int list;
  mutable upper : int;
  mutable bodies_left : int;
  first_meta : int;
  solved : bytes;
}

(* How long a walk may go on. *)
type scan =
  | Shape  (** a small probe *)
  | Clause  (** the whole clause, at a charge *)
  | Instances of int ref
      (** shared by the solutions of a clause; charged like it at first *)
  | Local of local_scan
      (** A charged scan through local definitions before the group. *)
  | Retained of int ref  (** shared by the retained calls of a clause *)

let scan_limit = 1 lsl 16
let clause_limit = 1 lsl 23
let retained_scan () = Retained (ref scan_limit)
let instance_scan () = Instances (ref scan_limit)
let local_limit = 1 lsl 26

(* Whether a shared scan has nothing left. *)
let is_spent = function
  | Retained left -> !left <= 0
  | Instances left -> !left < -clause_limit
  | Local _ -> false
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
    | Local _ when !remaining >= -local_limit -> ()
    | _ -> raise Possible);
    (* After the initial blocks of 128 raw nodes, charge a step for
       every eight visits instead of switching to full readback.
       The application probes pay separately for each lookup. *)
    let mask =
      match walk.scan with
      | Local _ -> 7
      | _ -> if !remaining < -clause_limit then 7 else 127
    in
    if !remaining land mask = mask then Term.tick walk.core)

(* Retained and local scans also count the leaves of a value. *)
let leaf walk =
  match walk.scan with Retained _ | Local _ -> step walk | _ -> ()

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
      if may_be_member walk id && not (earlier_body walk id) then (
        leaf walk;
        raise Possible);
      step walk;
      elims walk spine
  | Term.VCon (_, fields) ->
      step walk;
      operands walk fields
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

and operands walk = function
  | [] -> ()
  | cell :: rest ->
      operand walk cell;
      operands walk rest

and elims walk = function
  | [] -> ()
  | frame :: rest ->
      (match frame with
      | Term.EApp cell -> operand walk cell
      | Term.EProj _ -> leaf walk);
      elims walk rest

and closure walk { Term.env; body } =
  operands walk env;
  syntax walk body

and annotations walk (binder : Term.binder) =
  Option.iter (syntax walk) binder.tactic;
  match binder.transport_levels with
  | Term.Open_levels (source, target) ->
      syntax walk source;
      syntax walk target
  | Term.Unknown_levels | Term.Closed_levels _ -> ()

(* The local pass uses a bounded table for recent solutions. Restore a
   nesting slot only after the whole image is independent. Older ids still
   share the small list and its total entry limit. *)
and solution walk meta =
  match walk.core.metas.(meta).solution with
  | None -> raise Possible
  | Some solved -> (
      match walk.scan with
      | Local scan when meta >= scan.first_meta ->
          let index = meta - scan.first_meta in
          if Bytes.get scan.solved index = '\000' then (
            if walk.solutions_left = 0 then raise Possible;
            walk.solutions_left <- walk.solutions_left - 1;
            value walk solved;
            walk.solutions_left <- walk.solutions_left + 1;
            Bytes.set scan.solved index '\001')
      | _ ->
          if not (List.mem meta walk.independent) then (
            if walk.solutions_left = 0 then raise Possible;
            walk.solutions_left <- walk.solutions_left - 1;
            value walk solved;
            walk.independent <- meta :: walk.independent))

(* A section can introduce a local name for an earlier operation. Its
   inferred parameters can themselves contain solved metas. Inspect
   the entire straight-line definition before treating the head as
   independent. Only follow decreasing ids and publish on return. *)
and earlier_body walk id =
  match walk.scan with
  | Local scan
    when id >= 0 && id < scan.upper && id < Term.global_count walk.core -> (
      if List.mem id scan.definitions then true
      else if scan.bodies_left = 0 then false
      else
        let entry = Term.global walk.core id in
        match entry.definition with
        | Term.Function { tree = Some tree; constant; builtin = None }
          when not entry.sealed ->
            let rec inspect n = function
              | Term.Bind more when n > 0 ->
                  step walk;
                  inspect (n - 1) more
              | Term.Body body -> syntax walk body
              | _ -> raise Possible
            in
            let previous = scan.upper in
            scan.upper <- id;
            scan.bodies_left <- scan.bodies_left - 1;
            Option.iter (value walk) constant;
            inspect 64 tree;
            scan.upper <- previous;
            scan.definitions <- id :: scan.definitions;
            true
        | _ -> false)
  | _ -> false

and syntax walk term =
  step walk;
  match term with
  | Term.Def id ->
      if may_be_member walk id && not (earlier_body walk id) then raise Possible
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
  | Term.App (fn, argument)
    when !(walk.remaining) < 0
         && match walk.scan with Local _ -> false | _ -> true ->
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
        | Local _ -> ref 0
        | Shape | Clause -> ref scan_limit);
      applications = Visited.create ();
      solutions_left = max_solutions;
      independent = [];
    }
  in
  match read walk with
  | () -> Earlier
  | exception Possible -> Inspect walk.independent

(* An incomplete first pass may have encountered a section copy. Retry
   against the same completion boundary, also inspecting straight-line
   definitions strictly before the first group member. *)
let independent_clause scan (core : Term.t) boundary functions term =
  match scan with
  | Instances _
    when boundary > 0
         && boundary = core.scope.completed_globals
         && core.fuel >= 1 lsl 25
         && core.faces.path < 0
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && (is_spent scan
            || Term.meta_count core - core.scope.completed_metas > max_solutions
            ) ->
      let upper = Termination_terms.first_member functions in
      upper > boundary
      && upper < Term.global_count core
      &&
      let count = Term.meta_count core in
      let size = min count 65536 in
      let local =
        Local
          {
            upper;
            definitions = [];
            bodies_left = 64;
            first_meta = count - size;
            solved = Bytes.make size '\000';
          }
      in
      not
        (needs_inspection
           (references local core boundary (fun walk -> syntax walk term)))
  | _ -> false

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
