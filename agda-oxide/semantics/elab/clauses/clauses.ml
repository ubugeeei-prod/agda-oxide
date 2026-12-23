let normalize, select_literal, absurd_shadowing =
  Clauses_refinement.(normalize, select_literal, absurd_shadowing)

exception Undecided_split = Clauses_proof_elimination.Undecided_split
exception Stuck_split = Clauses_proof_elimination.Stuck_split

let apply_endpoint, public_owner, empty_argument, declared_path_argument =
  Clauses_proof_elimination.
    (apply_endpoint, public_owner, empty_argument, declared_path_argument)

let erased_field, lazy_index, aliases, refresh_target =
  Clauses_proof_elimination.(erased_field, lazy_index, aliases, refresh_target)

let finish, finish_in_scope = Clauses_reachable_rows.(finish, finish_in_scope)

let introduce, absurd_field, split_literal, projection_source =
  Clauses_branches.(introduce, absurd_field, split_literal, projection_source)

let split = Clauses_split.split

let rec compile ?(before_index = false) e (p : Session.problem) =
  let normalized, bounds = normalize e p [] in
  let tree =
    match normalized.Session.rows with
    | [] -> (
        match e.Session.clause_mode with
        | Session.Partial owner
        | Session.Absurd_rest owner
        | Session.Check_forced owner
        | Session.Own_context (owner, _)
          when owner = normalized.owner ->
            Term.Unreachable
        | _ ->
            let patterns =
              match p.rows with row :: _ -> row.Session.rest | [] -> []
            in
            cover_missing e normalized patterns)
    | row :: _ -> compile_normal ~before_index e normalized row
  in
  List.fold_right (fun term tree -> Term.Bound (term, tree)) bounds tree

(* Upstream reports a missing case unless a type in its telescope, the
   trailing arguments included, has no constructor (decision 0615). *)
and cover_missing (e : Session.state) p (patterns : Session.arg_pattern list) =
  (* Coverage.coverageCheck gates only the final checkEmptyTel pass.
     The split heuristic in precomputed_cover still checks emptiness. *)
  match
    if Options.infer_absurd_clauses e.options then empty_argument e p else None
  with
  | Some tree -> tree
  | None -> (
      let bind_missing binder domain target patterns =
        let slot = p.Session.ctx.level in
        let ctx = Session.bind e p.ctx "" binder domain in
        let exposed =
          {
            Session.exposed_slot = slot;
            Session.exposed_visibility = binder.Term.visibility;
            Session.exposed_name = binder.name;
            retained_at = None;
          }
        in
        Term.Bind
          (cover_missing e
             {
               p with
               Session.ctx;
               Session.target;
               Session.exposed = exposed :: p.exposed;
             }
             patterns)
      in
      let missing () =
        let arguments =
          List.rev_map
            (fun exposed ->
              Session.show e p.ctx
                (Context.slot_value e.core p.ctx exposed.Session.exposed_slot))
            p.exposed
        in
        let message =
          "incomplete pattern matching: no clause covers "
          ^ String.concat " "
              (List.map (fun text -> "(" ^ text ^ ")") arguments)
        in
        (* A where helper's use can still determine an index that makes
           this telescope empty. Retry the entire split in that case. *)
        if
          e.defer_local_types
          && Option.is_some e.postponed_definitions
          && List.exists
               (fun exposed ->
                 let slot = exposed.Session.exposed_slot in
                 Context.slot_bound p.ctx slot
                 && Session.term_has_meta e
                      (Session.quote e p.ctx (Context.slot_type p.ctx slot)))
               p.exposed
        then raise (Stuck_split (p.owner_token, message))
        else Session.fail e p.owner_token message
      in
      match Eval.force e.core p.target with
      | Term.VPi (binder, domain, closure) ->
          let rest =
            match patterns with
            | arg :: rest
              when Patterns.matches_argument binder arg.Session.visibility
                     arg.argument ->
                rest
            | _ when binder.Term.visibility <> Term.Explicit -> patterns
            | _ -> []
          in
          let target =
            Eval.instantiate e.core closure (Term.VRigid (p.ctx.level, []))
          in
          bind_missing binder domain target rest
      | other -> (
          (* Only a written interval pattern exposes the following
             telescope. A lambda on the right does not add a pattern. *)
          match patterns with
          | {
              Session.visibility = Term.Explicit;
              Session.argument = None;
              Session.pattern = Session.P_var _ | Session.P_wild;
              Session.origin;
            }
            :: rest
            when Options.infer_absurd_clauses e.options -> (
              match Session.path_type e other with
              | Some (_, family, _, _) when declared_path_argument e p ->
                  let target =
                    Eval.apply e.core family (Term.VRigid (p.ctx.level, []))
                  in
                  bind_missing (Term.explicit "")
                    (Session.interval_type e origin)
                    target rest
              | _ -> missing ())
          | _ -> missing ()))

and compile_normal ~before_index (e : Session.state) p row =
  match row.Session.active with
  | [] ->
      if row.rest <> [] then introduce ~compile e p row
      else
        let needs_hidden =
          (* Like upstream's [insertImplicitPatterns ExpandLast], a clause
             binds the hidden arguments that follow its last pattern, so
             its body cannot bind them again with a hidden lambda. *)
          row.trailing = Session.As_written
          &&
          match Eval.force e.core p.Session.target with
          | Term.VPi (binder, _, _) -> binder.Term.visibility <> Term.Explicit
          | _ -> false
        in
        if needs_hidden then introduce ~compile e p row else finish e p row
  | [ (Session.P_con _, slot) ] when row.rest <> [] && lazy_index e p slot ->
      introduce ~compile ~before_index:true e p row
  | active ->
      (* Reorder only the two split candidates. Keep the source order
         of fields when [normalize] specializes the rows in each branch. *)
      let active = if before_index then List.rev active else active in
      (* Try another split when its refinements can settle an earlier
         one. A later constructor pattern can supply a constraint even
         when its argument has yet to be introduced. *)
      let pending () =
        row.rest <> []
        &&
        match Eval.force e.core p.target with Term.VPi _ -> true | _ -> false
      in
      let rec attempt ~checked ~skipped first = function
        | [] when skipped ->
            (* Upstream tries the variables of the arguments that have yet
               to be introduced, then every variable again with partial
               covering allowed. *)
            if
              pending ()
              && List.exists
                   (fun (argument : Session.arg_pattern) ->
                     match argument.pattern with
                     | Session.P_con _ | Session.P_literal _ | Session.P_as _ ->
                         true
                     | _ -> false)
                   row.rest
            then introduce ~compile e p row
            else attempt ~checked:false ~skipped:false None active
        | [] -> (
            match first with
            | Some (token, message) ->
                if pending () then introduce ~compile e p row
                else raise (Stuck_split (token, message))
            | None -> raise (Term.Internal "no split to attempt"))
        | (pattern, slot) :: rest -> (
            let token, absurd =
              match pattern with
              | Session.P_con (_, _, token) | Session.P_forced (_, _, token) ->
                  (token, false)
              | Session.P_literal (_, token) -> (token, false)
              | Session.P_absurd token -> (token, true)
              | _ -> (row.rhs.node.token, false)
            in
            if absurd then absurd_shadowing e p.ctx row token;
            match Eval.force e.core (Context.slot_value e.core p.ctx slot) with
            | Term.VRigid (variable, [])
              when checked
                   && (match pattern with
                      | Session.P_con _ -> true
                      | _ -> false)
                   && blocks_later e row rest
                   && (not (own_context e p))
                   && not (precomputed_cover e p variable) ->
                (* As upstream's [split'] without partial covering, leave
                   this variable for a later one. *)
                attempt ~checked ~skipped:true first rest
            | Term.VRigid (variable, []) -> (
                match
                  match pattern with
                  | Session.P_literal _ ->
                      split_literal ~compile e p variable token
                  | Session.P_forced _ -> (
                      match
                        Eval.force e.core (Context.slot_type p.ctx variable)
                      with
                      | Term.VDef (data, _) when Term.eta_record e.core data ->
                          split ~compile e p row variable false token
                      | _ ->
                          raise
                            (Undecided_split
                               (token, "the dotted constructor is not forced")))
                  | Session.P_con _ -> (
                      let inferred =
                        match (row.rest, p.rows) with
                        | ( [ { Session.pattern = Session.P_absurd _; _ } ],
                            _ :: _ :: _ )
                          when variable = slot
                               && Indices.direct_argument p slot
                               && not (precomputed_cover e p slot) ->
                            Clauses_refinement.absurd_index e p slot
                        | _ -> None
                      in
                      match inferred with
                      | None -> (
                          let source = projection_source e p variable in
                          match
                            if variable = slot && source = slot then
                              Indices.forced_split e p slot
                            else None
                          with
                          | None ->
                              split ~compile ~source:slot e p row source false
                                token
                          | Some (index, expected) ->
                              let branch ?before_index e (p : Session.problem) =
                                (* Only the first row forces this constructor. *)
                                let rows =
                                  match
                                    (Patterns.canonical e p.ctx index, p.rows)
                                  with
                                  | Some (head, _), _ :: rest
                                    when head <> expected ->
                                      rest
                                  | _ -> p.rows
                                in
                                compile ?before_index e { p with rows }
                              in
                              split ~compile:branch e p row index false token)
                      | Some (index, heads) ->
                          (* Splitting preserves row order. Discard exactly
                             the clauses whose inferred head conflicts. *)
                          let branch ?before_index e (p : Session.problem) =
                            let rows =
                              match Patterns.canonical e p.ctx index with
                              | None -> p.rows
                              | Some (head, _) ->
                                  List.fold_left2
                                    (fun acc row expected ->
                                      Term.tick e.Session.core;
                                      if head = expected then row :: acc
                                      else acc)
                                    [] p.rows heads
                                  |> List.rev
                            in
                            compile ?before_index e { p with rows }
                          in
                          split ~compile:branch e p row index false token)
                  | _ -> split ~compile e p row variable absurd token
                with
                | tree -> tree
                | exception Undecided_split (token, message) ->
                    attempt ~checked ~skipped
                      (if first = None then Some (token, message) else first)
                      rest)
            | Term.VLit literal
              when match pattern with Session.P_literal _ -> true | _ -> false
              ->
                compile e
                  { p with Session.rows = select_literal e p slot literal }
            | Term.VDef _ when absurd && erased_field e p slot -> (
                (* An irrelevant constructor field has no variable to split,
                   but an absurd pattern only needs its type to be empty.
                   Another split may still refine that type. *)
                match absurd_field ~compile e p row slot token with
                | tree -> tree
                | exception Undecided_split (token, message) ->
                    attempt ~checked ~skipped
                      (if first = None then Some (token, message) else first)
                      rest)
            | other ->
                Session.fail e token
                  ("cannot match on " ^ Session.show e p.ctx other
                 ^ ": it is not a variable or a constructor"))
      in
      attempt ~checked:true ~skipped:false None active

(* A clause compiled alone for its own context has no missing cases to
   report, so the choice of split cannot change coverage. *)
and own_context e (p : Session.problem) =
  match e.Session.clause_mode with
  | Session.Own_context (owner, _) -> owner = p.owner
  | _ -> false

(* Whether the first clause has another blocking position after these
   patterns: a constructor or literal pattern on a variable, or one in an
   argument that has yet to be introduced. Upstream never skips its last
   blocking variable. *)
and blocks_later e (row : Session.row) rest =
  let rec constrains = function
    | Session.P_con _ | Session.P_forced _ | Session.P_literal _ -> true
    | Session.P_as (_, _, pattern) -> constrains pattern
    | Session.P_var _ | Session.P_wild | Session.P_dot _ | Session.P_absurd _ ->
        false
  in
  (* A pattern at a position that is no longer a variable counts as well:
     when it is the only one left, every pattern is tried again. *)
  List.exists
    (fun (pattern, _) ->
      Term.tick e.Session.core;
      constrains pattern)
    rest
  || List.exists
       (fun (argument : Session.arg_pattern) -> constrains argument.pattern)
       row.rest

(* Upstream's [cover] tries the blocking variables of the first clause in
   order. Unless partial covering is allowed, [split'] refuses a variable
   when every remaining clause has a constructor pattern there and the
   split would add a case for another constructor whose telescope has no
   empty type. Its missing cases are reported rather than shown empty by
   deeper splits, so the choice of variable decides coverage. *)
and precomputed_cover e p variable =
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

(* Whether an argument of the case has an empty type, including the
   arguments that the clauses have yet to introduce, as upstream inserts
   the trailing arguments before it checks the telescope. *)
and empty_telescope e (p : Session.problem) =
  Option.is_some (empty_argument e p)
  ||
  match Eval.force e.Session.core p.target with
  | Term.VPi (binder, domain, closure) ->
      let slot = p.ctx.level in
      let ctx = Session.bind e p.ctx "" binder domain in
      let target = Eval.instantiate e.core closure (Term.VRigid (slot, [])) in
      empty_telescope e { p with Session.ctx; Session.target }
  | _ -> false

(* If an earlier row splits [pack : Box (suc n)], even a wildcard in
   the next row inherits the successor. Check dotted heads against that
   row's own patterns before coverage. Stop at the leaf so declarations
   and right-hand sides are checked only in the real tree. *)
let rec has_forced = function
  | Session.P_forced _ -> true
  | Session.P_con (_, arguments, _) -> List.exists forced_argument arguments
  | Session.P_as (_, _, pattern) -> has_forced pattern
  | Session.P_var _ | Session.P_wild | Session.P_literal _ | Session.P_dot _
  | Session.P_absurd _ ->
      false

and forced_argument (arg : Session.arg_pattern) = has_forced arg.pattern

let check_forced e (p : Session.problem) (row : Session.row) =
  if
    List.exists forced_argument row.rest
    || List.exists (fun (pattern, _) -> has_forced pattern) row.active
  then (
    let node = { row.rhs.node with Session.used = false } in
    let isolated = { row with Session.rhs = { row.rhs with Session.node } } in
    let outer = e.Session.clause_mode in
    e.clause_mode <- Session.Check_forced p.owner;
    Fun.protect
      ~finally:(fun () -> e.clause_mode <- outer)
      (fun () -> ignore (compile e { p with Session.rows = [ isolated ] }));
    if not node.used then
      Session.fail e node.token "the dotted constructor is impossible")

(* Whether a split that [earlier] causes can reach [later] while [later]
   has a variable there. Constructors that tell the rows apart stop the
   comparison of their fields. When the positions of the two rows cannot
   be aligned, assume that it can. *)
let may_refine e (earlier : Session.row) (later : Session.row) =
  let rec pattern earlier later =
    Term.tick e.Session.core;
    match (earlier, later) with
    | Session.P_as (_, _, earlier), _ -> pattern earlier later
    | _, Session.P_as (_, _, later) -> pattern earlier later
    | ( (Session.P_con _ | Session.P_forced _ | Session.P_literal _),
        (Session.P_var _ | Session.P_wild | Session.P_dot _) ) ->
        true
    | ( ( Session.P_con (left, left_fields, _)
        | Session.P_forced (left, left_fields, _) ),
        ( Session.P_con (right, right_fields, _)
        | Session.P_forced (right, right_fields, _) ) ) ->
        List.exists (fun id -> List.mem id right) left
        && arguments left_fields right_fields
    | _ -> false
  and arguments earlier later =
    match (earlier, later) with
    | [], [] -> false
    | ( (left : Session.arg_pattern) :: earlier,
        (right : Session.arg_pattern) :: later )
      when left.Session.visibility = right.Session.visibility
           && Option.equal String.equal left.argument right.argument ->
        pattern left.pattern right.pattern || arguments earlier later
    | _ -> true
  in
  List.exists
    (fun (left, slot) ->
      match
        List.find_opt (fun (_, other) -> other = slot) later.Session.active
      with
      | Some (right, _) -> pattern left right
      | None -> (
          match left with
          | Session.P_var _ | Session.P_wild | Session.P_dot _ -> false
          | _ -> true))
    earlier.Session.active
  || (earlier.rest <> [] || later.rest <> [])
     && arguments earlier.rest later.rest

(* Agda checks each clause under its own patterns before it builds the
   case tree ([checkClause] before [coverageCheck]). Check each clause's
   body once in that context, in source order, so the splits of earlier
   clauses do not refine it and a later clause can use an earlier clause's
   named where module. A clause whose left-hand side cannot be compiled
   alone keeps leaf checking. Path endpoints are checked in the case tree,
   where earlier clauses can compute. *)
let own_contexts e (p : Session.problem) =
  let skipped (node : Session.node) =
    match e.Session.clause_mode with
    | Session.Partial owner
    | Session.Absurd_rest owner
    | Session.Check_forced owner
    | Session.Own_context (owner, _)
      when owner = p.owner ->
        true
    | Session.Uses_clause_functions { owner; helpers; _ } when owner = p.owner
      ->
        List.mem_assq node helpers
    | _ -> false
  in
  let check (row : Session.row) =
    let node = row.rhs.node in
    if
      skipped node
      || node.body = None && node.withs = [] && node.rewrites = []
         && row.rhs.rewrites = []
    then None
    else
      (* Record metavariable solutions until the leaf, so a left-hand side
         that fails alone leaves nothing behind. The body is checked
         without the trail: instance search only keeps what it found for
         termination when no trial can undo it. *)
      let core = e.core in
      let outer_trail = core.Term.solution_trail in
      let count = core.meta_count and solved = core.solved in
      let postponed = core.postponed
      and depth = core.depth
      and origin = core.origin in
      let committed = ref false in
      let commit () =
        if not !committed then (
          committed := true;
          match outer_trail with
          | None -> core.solution_trail <- None
          | Some earlier ->
              core.solution_trail <-
                Some (Option.value core.solution_trail ~default:[] @ earlier))
      in
      let own =
        {
          Session.own_reached = false;
          Session.own_result = None;
          Session.own_commit = commit;
        }
      in
      let used = node.used and outer = e.clause_mode in
      let obligations = e.obligations
      and instances = e.instance_obligations
      and constructors = e.constructor_obligations in
      (* Forget the left-hand side when the clause reached no leaf here.
         A split may have solved an instance that the case tree must
         search for again. *)
      let rollback () =
        if not own.own_reached then (
          Term.retract core
            (Option.value core.solution_trail ~default:[])
            ~count;
          core.solved <- solved;
          core.postponed <- postponed;
          core.depth <- depth;
          core.origin <- origin;
          core.solution_trail <- outer_trail;
          committed := true;
          e.obligations <- obligations;
          e.instance_obligations <- instances;
          e.constructor_obligations <- constructors)
      in
      e.clause_mode <- Session.Own_context (p.owner, own);
      core.solution_trail <- Some [];
      let restore () =
        rollback ();
        commit ();
        e.clause_mode <- outer;
        node.used <- used
      in
      match compile e { p with Session.rows = [ row ] } with
      | _ -> (
          restore ();
          match own.own_result with
          | Some checked ->
              Some
                {
                  checked with
                  Session.checked_base = p.ctx.Context.level;
                  Session.checked_base_exposed = List.length p.exposed;
                }
          | None -> None)
      | exception
          ( Session.Error _ | Stuck_split _ | Undecided_split _ | Term.Mismatch
          | Term.Internal _ )
        when not own.own_reached ->
          restore ();
          None
      | exception error ->
          restore ();
          raise error
  in
  (* Only a clause that an earlier one may refine needs its own context
     first. The clauses before it are checked too, in order. *)
  let rec last_refined index found earlier = function
    | [] -> found
    | (row : Session.row) :: rest ->
        let found =
          if List.exists (fun before -> may_refine e before row) earlier then
            index
          else found
        in
        last_refined (index + 1) found (row :: earlier) rest
  in
  match p.rows with
  | [] | [ _ ] -> []
  | rows ->
      let last = last_refined 0 (-1) [] rows in
      List.filter_map check (List.filteri (fun index _ -> index <= last) rows)

(* [postpone]: let a split that no clause could decide escape as
   [Stuck_split] for the caller to postpone the definition. *)
let compile ?(postpone = false) e p =
  try
    (match p.Session.rows with
    | [] | [ _ ] -> ()
    | rows -> List.iter (check_forced e p) rows);
    let outer = e.Session.checked_clauses in
    let checked = own_contexts e p in
    e.checked_clauses <- checked @ outer;
    Fun.protect
      ~finally:(fun () -> e.checked_clauses <- outer)
      (fun () -> compile e p)
  with Stuck_split (token, message) when not postpone ->
    Session.fail e token message

(* Check each absurd clause alone from the root of the definition, as
   upstream checks a clause's left-hand side before its coverage (decision
   0599). The clause must reach its end along some case, and the flags
   that mark clauses used by the case tree are kept. A split stuck on a
   metavariable escapes as for [compile ~postpone]. *)
let rec absurd = function
  | Session.P_absurd _ -> true
  | Session.P_con (_, arguments, _) | Session.P_forced (_, arguments, _) ->
      List.exists
        (fun (argument : Session.arg_pattern) -> absurd argument.pattern)
        arguments
  | Session.P_as (_, _, pattern) -> absurd pattern
  | Session.P_var _ | Session.P_wild | Session.P_literal _ | Session.P_dot _ ->
      false

(* A clause without a body that has an absurd pattern among its arguments. *)
let absurd_row (row : Session.row) =
  let node = row.rhs.node in
  node.Session.body = None && node.children = []
  && List.exists
       (fun (argument : Session.arg_pattern) -> absurd argument.pattern)
       row.rest

let check_absurd_clauses ?postpone e (p : Session.problem) =
  List.iter
    (fun (row : Session.row) ->
      let node = row.rhs.node in
      if absurd_row row then (
        let used = node.used and outer = e.Session.clause_mode in
        node.used <- false;
        e.clause_mode <- Session.Absurd_rest p.owner;
        Fun.protect
          ~finally:(fun () -> e.clause_mode <- outer)
          (fun () ->
            ignore (compile ?postpone e { p with Session.rows = [ row ] }));
        if not node.used then
          Session.fail e node.token
            "this absurd clause has no case: one of its constructor patterns \
             is impossible";
        node.used <- used))
    p.rows
