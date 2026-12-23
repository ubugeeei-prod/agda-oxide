exception Stuck_split = Clauses_proof_elimination.Stuck_split

let empty_argument, declared_path_argument, aliases, refresh_target =
  Clauses_proof_elimination.
    (empty_argument, declared_path_argument, aliases, refresh_target)

(* Patterns that need the shape of the value they stand for. *)
let rec constrains = function
  | Session.P_con _ | Session.P_forced _ | Session.P_literal _ -> true
  | Session.P_as (_, _, pattern) -> constrains pattern
  | Session.P_var _ | Session.P_wild | Session.P_dot _ | Session.P_absurd _ ->
      false

(* Whether the first clause has another blocking position after these
   patterns: a constructor or literal pattern on a variable, or one in an
   argument that has yet to be introduced. Upstream never skips its last
   blocking variable. *)
let blocks_later (e : Session.state) (row : Session.row) rest =
  (* A pattern at a position that is no longer a variable counts as well:
     when it is the only one left, every pattern is tried again. *)
  List.exists
    (fun (pattern, _) ->
      Term.tick e.core;
      constrains pattern)
    rest
  || List.exists
       (fun (argument : Session.arg_pattern) -> constrains argument.pattern)
       row.rest

(* A clause compiled alone for its own context has no missing cases to
   report, so the choice of split cannot change coverage. *)
let own_context (e : Session.state) (p : Session.problem) =
  match e.clause_mode with
  | Session.Own_context (owner, _) -> owner = p.owner
  | _ -> false

(* Whether an argument of the case has an empty type, including the
   arguments that the clauses have yet to introduce, as upstream inserts
   the trailing arguments before it checks the telescope. *)
let rec empty_telescope (e : Session.state) (p : Session.problem) =
  Option.is_some (empty_argument e p)
  ||
  match Eval.force e.core p.target with
  | Term.VPi (binder, domain, closure) ->
      let slot = p.ctx.level in
      let ctx = Session.bind e p.ctx "" binder domain in
      let target = Eval.instantiate e.core closure (Term.VRigid (slot, [])) in
      empty_telescope e { p with Session.ctx; target }
  | _ -> false

(* Upstream's [cover] tries the blocking variables of the first clause in
   order. Unless partial covering is allowed, [split'] refuses a variable
   when every remaining clause has a constructor pattern there and the
   split would add a case for another constructor whose telescope has no
   empty type. Its missing cases are reported rather than shown empty by
   deeper splits, so the choice of variable decides coverage. *)
let precomputed_cover e p variable =
  let owns = aliases e p variable in
  let rec constructors = function
    | Session.P_con (ids, _, _) | Session.P_forced (ids, _, _) -> Some ids
    | Session.P_as (_, _, pattern) -> constructors pattern
    | Session.P_var _ | Session.P_wild | Session.P_dot _ | Session.P_absurd _
    | Session.P_literal _ ->
        None
  in
  let rec gather used = function
    | [] -> Some used
    | (row : Session.row) :: rows -> (
        match
          List.find_map
            (fun (pattern, slot) ->
              Term.tick e.Session.core;
              if owns slot then constructors pattern else None)
            row.active
        with
        | Some ids -> gather (ids @ used) rows
        | None -> None)
  in
  match gather [] p.Session.rows with
  | None -> true
  | Some used -> (
      match Indices.constructor_cases e p variable with
      | None -> true
      | Some (_, cases) ->
          Array.for_all
            (fun (constructor, _, outcome) ->
              Term.tick e.core;
              List.mem constructor used
              ||
              match outcome with
              | Indices.Excluded | Indices.Undecided _ -> true
              | Indices.Refined (ctx, value) ->
                  let ctx =
                    Session.refine e ctx ~flexible:p.flexible variable value
                  in
                  empty_telescope e
                    {
                      p with
                      Session.ctx;
                      Session.target = refresh_target e ctx p.target;
                    })
            cases)

(* Whether to try a later pattern before splitting at this one, because the
   split would add a case that no clause covers. *)
let leaves_for_later e p row pattern value rest =
  match (value, pattern) with
  | Term.VRigid (variable, []), Session.P_con _ ->
      blocks_later e row rest
      && (not (own_context e p))
      && not (precomputed_cover e p variable)
  | _ -> false

let missing_case_message e (p : Session.problem) =
  let argument (exposed : Session.exposed) =
    let value = Context.slot_value e.Session.core p.ctx exposed.exposed_slot in
    "(" ^ Session.show e p.ctx value ^ ")"
  in
  "incomplete pattern matching: no clause covers "
  ^ String.concat " " (List.rev_map argument p.exposed)

let refuse_missing_case (e : Session.state) (p : Session.problem) =
  let has_open_type (exposed : Session.exposed) =
    let slot = exposed.exposed_slot in
    Context.slot_bound p.ctx slot
    && Session.term_has_meta e
         (Session.quote e p.ctx (Context.slot_type p.ctx slot))
  in
  let message = missing_case_message e p in
  (* A where helper's use can still determine an index that makes this
     telescope empty. Retry the entire split in that case. *)
  if
    e.defer_local_types
    && Option.is_some e.postponed_definitions
    && List.exists has_open_type p.exposed
  then raise (Stuck_split (p.owner_token, message))
  else Session.fail e p.owner_token message

(* Bind an argument that no clause has. *)
let bind_missing e (p : Session.problem) (binder : Term.binder) domain target =
  let exposed =
    {
      Session.exposed_slot = p.ctx.level;
      exposed_visibility = binder.visibility;
      exposed_name = binder.name;
      retained_at = None;
    }
  in
  {
    p with
    Session.ctx = Session.bind e p.ctx "" binder domain;
    target;
    exposed = exposed :: p.exposed;
  }

(* Upstream reports a missing case unless a type in its telescope, the
   trailing arguments included, has no constructor (decision 0615).
   [patterns] are the first clause's patterns for the trailing arguments. *)
let rec cover_missing (e : Session.state) (p : Session.problem)
    (patterns : Session.arg_pattern list) =
  let infers_absurd = Options.infer_absurd_clauses e.options in
  let variable = Term.VRigid (p.ctx.level, []) in
  (* Coverage.coverageCheck gates only the final checkEmptyTel pass. The split
     heuristic in [precomputed_cover] still checks emptiness. *)
  match if infers_absurd then empty_argument e p else None with
  | Some tree -> tree
  | None -> (
      match (Eval.force e.core p.target, patterns) with
      | Term.VPi (binder, domain, closure), _ ->
          let rest =
            match patterns with
            | pattern :: rest
              when Patterns.matches_argument binder pattern.visibility
                     pattern.argument ->
                rest
            | _ when binder.Term.visibility <> Term.Explicit -> patterns
            | _ -> []
          in
          let target = Eval.instantiate e.core closure variable in
          Term.Bind
            (cover_missing e (bind_missing e p binder domain target) rest)
      (* Only a written interval pattern exposes the following telescope. A
         lambda on the right does not add a pattern. *)
      | ( type_,
          {
            Session.visibility = Term.Explicit;
            argument = None;
            pattern = Session.P_var _ | Session.P_wild;
            origin;
          }
          :: rest )
        when infers_absurd -> (
          match Session.path_type e type_ with
          | Some (_, family, _, _) when declared_path_argument e p ->
              let target = Eval.apply e.core family variable in
              let interval = Session.interval_type e origin in
              let binder = Term.explicit "" in
              Term.Bind
                (cover_missing e (bind_missing e p binder interval target) rest)
          | _ -> refuse_missing_case e p)
      | _ -> refuse_missing_case e p)
