module Members = Termination_members
module Reachability = Termination_reachability
module Terms = Termination_terms

type member = int * int * Term.function_ * Term.tree

type t = {
  state : Session.state;
  functions : member list;
  (* The earliest function of the group. *)
  first_member : int;
}

let create state functions =
  { state; functions; first_member = Terms.first_member functions }

(* A dependent projection with two universe levels already has five
   arguments. Longer consumers can carry the same proof in several
   inferred parameters. The look is linear in the application, as is
   every way to find its members. *)
let rec completed_application core arity = function
  | Term.App (fn, _) -> completed_application core (arity + 1) fn
  | Term.Def id ->
      arity >= 5 && id >= 0 && id < core.Term.scope.completed_globals
  | _ -> false

(* A local consumer may receive the same proof in two inferred indices
   and again in its explicit arguments. The variable itself cannot be
   a group member. Still scan every argument for calls. *)
let local_consumer = function
  | Term.App
      (Term.App (Term.App (Term.App (Term.Var _, Term.App _), Term.App _), _), _)
    ->
      true
  | _ -> false

let is_completed core id = id >= 0 && id < core.Term.scope.completed_globals

(* A checked constructor of two function fields. *)
let packs_functions core = function
  | Term.App (Term.App (Term.Con id, Term.Lam _), Term.Lam _) ->
      is_completed core id
  | _ -> false

(* A checked projection whose receiver is itself an application. *)
let projects_application core = function
  | Term.App (Term.App (Term.App (Term.Def id, _), _), Term.App _) ->
      is_completed core id && Eval.first_field core id
  | _ -> false

(* How to find the functions that a clause mentions. *)
type strategy =
  (* Substitute every solution, and read the whole term. *)
  | Expand
  (* Follow only the solutions that can mention a global from [first] on.
     When a [bounded] scan runs out, it inspects the full solution. *)
  | Scan of { first : int; bounded : bool }
  (* Expand only when the scan cannot prove the term independent of the
     globals from [first] on. *)
  | Probe of { first : int; mode : Reachability.scan }

(* A clause starts under plain variables. Its solved arguments can unfold a
   large proof of a path even when it can only reach earlier definitions. This
   ordering holds for every inference mode. *)
let strategy { state = e; first_member; _ } term =
  let core = e.core in
  let completed = core.scope.completed_globals in
  let boundary = min first_member completed in
  let unique = core.call_inference = Term.Unique in
  let discards_calls = unique && not core.retain_calls in
  if core.operand_capture <> None || Eval.rewriting_active core then Expand
  else if
    (* A previously trusted constant can contain an infinite tail. The raw
       scan still follows solutions that can mention this group, without
       normalizing earlier closed definitions. *)
    core.faces.path >= 0 || Session.Ids.length e.session.assumed_terminating > 0
  then Scan { first = first_member; bounded = false }
  else if discards_calls && packs_functions core term then
    (* Two function fields can share large proofs through the inferred
       projection arguments in their bodies. Charge the full clause scan
       instead of materializing those proofs. *)
    Scan { first = boundary; bounded = false }
  else if core.call_inference = Term.Lossy then
    Scan { first = first_member; bounded = true }
  else if
    completed > 0
    && (Session.Ids.length e.session.instance_terms > 0
       || discards_calls
          && (completed_application core 0 term || local_consumer term))
  then
    (* A completed proof or dictionary can occur in every solved argument.
       A large closure can capture unrelated terms that readback never uses.
       Share the bounded probe across the clause and its solutions. *)
    if unique then Scan { first = boundary; bounded = true }
    else Probe { first = boundary; mode = Reachability.Shape }
  else if unique && completed > 0 && projects_application core term then
    (* The family of an inner projection can contain a long-running proof.
       Only skip its expansion when the bounded scan proves every argument
       and solved term independent of this group. *)
    Probe { first = boundary; mode = Reachability.retained_scan () }
  else Expand

(* Add the functions of the group that [term], under [count] variables,
   mentions to [found]. As RecCheck reads a clause, an instance that search
   found is the term it found, not the solution's value, which has already
   unfolded it. [fuel] bounds the instances within instances. *)
let rec add_term ?(fuel = 8) t count found term =
  let e = t.state in
  let expand () =
    Members.mentioned_members e.core t.functions found
      (Unify.instantiate_solved e.core count term)
  in
  let found =
    match strategy t term with
    | Expand -> expand ()
    | Scan { first; bounded } ->
        let projection =
          if bounded && e.core.call_inference = Term.Lossy then
            Some
              (fun id ->
                (not (Terms.group_member id t.functions))
                && Termination_projections.only_projects e first id)
          else None
        in
        Members.clause_members ?projection ~bounded e.core first t.functions
          count found term
    | Probe { first; mode } ->
        if Reachability.may_reach_member ~mode e.core first [] term then
          expand ()
        else found
  in
  let rec add_instances found = function
    | Term.Meta meta when fuel > 0 -> (
        match Session.Ids.find_opt e.session.instance_terms meta with
        | Some (count, term) -> add_term ~fuel:(fuel - 1) t count found term
        | None -> found)
    | Term.App (fn, argument) -> add_instances (add_instances found fn) argument
    | Term.Lam (_, body) | Term.Proj (body, _, _) -> add_instances found body
    | Term.Pi (_, domain, body) ->
        add_instances (add_instances found domain) body
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        add_instances found level
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
  in
  if Session.Ids.length e.session.instance_terms = 0 then found
  else add_instances found term

(* Add those that the clauses of a case tree mention. *)
let rec add_tree t count found = function
  | Term.Bind rest -> add_tree t (count + 1) found rest
  | Term.Bound (term, rest) ->
      add_tree t (count + 1) (add_term t count found term) rest
  | Term.Body term -> add_term t count found term
  | Term.Split { branches; _ } ->
      Iarray.fold_left
        (fun found branch ->
          match branch with
          | Some (fields, subtree) -> add_tree t (count + fields) found subtree
          | None -> found)
        found branches
  | Term.Split_literal { cases; fallback; _ } ->
      let found =
        Iarray.fold_left
          (fun found (_, subtree) -> add_tree t count found subtree)
          found cases
      in
      add_tree t count found fallback
  | Term.Copattern { fields; _ } ->
      Iarray.fold_left (fun found field -> field :: found) found fields
  | Term.Unreachable -> found

(* The functions of the group that a function's type and clauses mention. *)
let of_function t id tree =
  let core = t.state.core in
  let in_type =
    Members.mentioned_members core t.functions []
      (Term.global core id).Term.type_
  in
  Term.tick core;
  List.filter
    (fun other -> Terms.group_member other t.functions)
    (add_tree t 0 in_type tree)
