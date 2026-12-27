(* The members of a mutual group that a term mentions, once its solved
   metavariables are read. *)

module Reachability = Termination_reachability
module Visited = Shared_visits

let group_member = Termination_terms.group_member

(* The members of the group that [term] mentions, added to [found] once
   each. An instantiated clause can be far larger than the clause, and
   the walk should not allocate for every other definition it meets. *)
let mentioned_members core (functions @ local) found term =
  let seen = Visited.create () in
  let rec go found = function
    | Term.Def id ->
        if group_member id functions && not (List.mem id found) then id :: found
        else found
    | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
    | Term.Lam (_, body)
    | Term.Proj (body, _, _)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        go found body
    | Term.Pi (_, domain, body) -> go (go found domain) body
    | Term.App (fn, argument) as term ->
        Visited.visit core seen term ~hit:found (fun () ->
            go (go found fn) argument)
        [@nontail]
  in
  go found term [@nontail]

(* The walk over a clause whose metavariables have solutions. *)
type ('declaration, 'arity, 'tree) clause = {
  core : Term.t;
  first_member : int;
  functions : (int * 'declaration * 'arity * 'tree) list;
  projection : (int -> bool) option;
  independent : int list;
      (** solutions that cannot reach a member on bare variables *)
  scan : Reachability.scan;
  applied : Reachability.scan;
      (** The source scan can spend its entire allowance before the first solved
          argument. Reserve one shared scan of applied values for the clause. A
          spent scan still requires exact readback. *)
  dense : Reachability.scan;
      (** Retained applications can close over proofs too large for both short
          scans. Use the charged instance walk once per clause before
          materializing those proofs. A possible call or a spent walk still goes
          through the same readback as before. *)
  mutable read_instance : bool;
  mutable found : int list;
  mutable graph : Value_graph.walk or_null;
      (** What the solutions reach, read across the clause. *)
}

let collect clause id =
  if group_member id clause.functions && not (List.mem id clause.found) then
    clause.found <- id :: clause.found

let rec applies_to_variables = function
  | Term.App (fn, Term.Var _) -> applies_to_variables fn
  | Term.Meta _ -> true
  | _ -> false

(* The first application may contain the capture that spent the clause scan.
   After reading it, share one further instance scan across later solutions
   on bare variables. Any doubt still needs full readback. *)
let needs_reading_again clause term =
  match clause.scan with
  | Reachability.Instances _
    when Reachability.is_spent clause.scan
         && not (Reachability.is_spent clause.applied) ->
      if clause.read_instance then
        (not (applies_to_variables term))
        || Reachability.may_reach_member ~mode:clause.applied clause.core
             clause.first_member [] term
      else (
        clause.read_instance <- true;
        true)
  | _ -> true

(* Whether the solution of [meta], applied as in [term], can hold a call. The
   first scan can stop on a later declaration in a sibling. An already
   inspected solution still cannot reach a group member on bare variables. Any
   other argument can introduce a call or disappear during evaluation. *)
let needs_reading clause meta term =
  (not (applies_to_variables term && List.mem meta clause.independent))
  && Reachability.may_reach_member ~mode:clause.scan clause.core
       clause.first_member [] term
  && needs_reading_again clause term

(* Collect the calls in a value from its raw form, and return whether some may
   remain. If the syntax scan runs out in the middle of an applied value,
   that value goes on to the dense scan. The smaller reserve stays for later
   arguments, which one large value would otherwise leave to quotation.
   Collection is idempotent. *)
let leaves_calls clause size value =
  let { core; scan; _ } = clause in
  let record id =
    collect clause id;
    false
  in
  let inspect mode =
    Reachability.readback_calls ?projection:clause.projection ~mode core
      clause.first_member record size value
  in
  match scan with
  | Reachability.Retained _ ->
      inspect (if Reachability.is_spent scan then clause.applied else scan)
      && inspect clause.dense
  | Reachability.Instances _ ->
      (* Once the raw scan is spent, collect calls during shared
         readback. A flexible head still needs quotation to find
         calls in its arguments. *)
      inspect scan
      && ((not (Reachability.is_spent scan))
         || Eval.readback_may_call core size record value)
  | Reachability.Shape | Reachability.Clause | Reachability.Local _ ->
      inspect scan

let exact_steps = 1 lsl 20

(* Collect every member that the normal form of [value] can mention. A member
   that it does not mention only joins a larger component: the calls of a
   component are read from its clauses later. *)
let collect_reachable clause value =
  let definition id =
    collect clause id;
    id >= clause.first_member && not (group_member id clause.functions)
  in
  let graph =
    match clause.graph with
    | This graph -> graph
    | Null ->
        let graph =
          Value_graph.start clause.core
            { Value_graph.ignore_all with definition }
        in
        clause.graph <- This graph;
        graph
  in
  Value_graph.read graph value

let read_solution clause size term =
  let core = clause.core in
  let variable index =
    { Term.operand_raw = Term.VRigid (size - 1 - index, []) }
  in
  let value = Eval.eval core (List.init size variable) term in
  if leaves_calls clause size value then
    let exact () =
      mentioned_members core clause.functions clause.found
        (Eval.quote core size value)
    in
    match Term.attempt core ~steps:exact_steps exact with
    | Some found -> clause.found <- found
    | None -> (
        try collect_reachable clause value
        with Value_graph.Unread -> clause.found <- exact ())

(* Collect the same heads as [mentioned_members] after instantiation.
   Like [Unify.instantiate_solved], evaluate a solved application as a
   whole: a solution may discard an argument. Never inspect intermediate
   prefixes as independent calls. *)
let rec visit clause size term =
  match Unify.application_head term with
  | Term.Meta meta when Term.meta_solved clause.core meta ->
      if needs_reading clause meta term then read_solution clause size term
  | _ -> visit_parts clause size term

and visit_parts clause size = function
  | Term.App (fn, argument) ->
      visit_parts clause size fn;
      visit clause size argument
  | Term.Pi (_, domain, body) ->
      visit clause size domain;
      visit clause (size + 1) body
  | Term.Lam (_, body) -> visit clause (size + 1) body
  | Term.Proj (body, _, _)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      visit clause size body
  | Term.Def id -> collect clause id
  | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> ()

let inspect_clause ?projection scan core first_member functions count found
    independent term =
  let clause =
    {
      core;
      first_member;
      functions;
      projection;
      independent;
      scan;
      applied =
        (match scan with
        | Reachability.Retained _ ->
            Reachability.Retained (ref (4 * Reachability.scan_limit))
        | Reachability.Instances _ -> Reachability.instance_scan ()
        | Reachability.Shape | Reachability.Clause | Reachability.Local _ ->
            scan);
      dense = Reachability.instance_scan ();
      read_instance = false;
      found;
      graph = Null;
    }
  in
  visit clause count term;
  clause.found

(* Retained calls can capture large environments. Share the bounded probe
   across this clause, its solutions and all subvalues. Flexible heads
   and spent probes require ordinary quotation of the argument. *)
let clause_members ?projection ?(bounded = false) core first_member functions
    count found term =
  (* Ordinary instances can carry shared evidence large enough to
     exhaust a shape probe while staying cheap to inspect in raw form.
     Keep the clause walk and its charges up to the dense charging
     threshold. Beyond it, inspect the complete solved application. *)
  let scan =
    if not bounded then Reachability.Clause
    else if core.Term.call_inference = Term.Unique then
      Reachability.instance_scan ()
    else Reachability.retained_scan ()
  in
  match
    Reachability.references scan core first_member (fun walk ->
        Reachability.syntax walk term)
  with
  | Reachability.Earlier -> found
  | Reachability.Inspect _
    when Reachability.independent_clause scan core first_member functions term
    ->
      found
  | Reachability.Inspect independent ->
      inspect_clause ?projection scan core first_member functions count found
        independent term
