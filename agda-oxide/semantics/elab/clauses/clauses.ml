let normalize = Clauses_normalization.normalize

let select_literal, absurd_shadowing, absurd_index =
  Clauses_refinement.(select_literal, absurd_shadowing, absurd_index)

exception Undecided_split = Clauses_proof_elimination.Undecided_split
exception Stuck_split = Clauses_proof_elimination.Stuck_split

let apply_endpoint, public_owner, erased_field, lazy_index =
  Clauses_proof_elimination.
    (apply_endpoint, public_owner, erased_field, lazy_index)

let finish, finish_in_scope = Clauses_reachable_rows.(finish, finish_in_scope)

let introduce, absurd_field, split_literal, projection_source =
  Clauses_branches.(introduce, absurd_field, split_literal, projection_source)

let split = Clauses_split.split

let cover_missing, leaves_for_later, precomputed_cover =
  Clauses_coverage.(cover_missing, leaves_for_later, precomputed_cover)

(* Like upstream's [insertImplicitPatterns ExpandLast], a clause binds the
   hidden arguments that follow its last pattern, so its body cannot bind
   them again with a hidden lambda. *)
let binds_hidden_arguments (e : Session.state) (p : Session.problem)
    (row : Session.row) =
  row.trailing = Session.As_written
  &&
  match Eval.force e.core p.target with
  | Term.VPi (binder, _, _) -> binder.Term.visibility <> Term.Explicit
  | _ -> false

let has_pending_argument (e : Session.state) (p : Session.problem)
    (row : Session.row) =
  row.rest <> []
  && match Eval.force e.core p.target with Term.VPi _ -> true | _ -> false

let has_blocking_argument (row : Session.row) =
  List.exists
    (fun (argument : Session.arg_pattern) ->
      match argument.pattern with
      | Session.P_con _ | Session.P_literal _ | Session.P_as _ -> true
      | _ -> false)
    row.rest

let is_absurd = function Session.P_absurd _ -> true | _ -> false

let pattern_token (row : Session.row) = function
  | Session.P_con (_, _, token)
  | Session.P_forced (_, _, token)
  | Session.P_literal (_, token)
  | Session.P_absurd token ->
      token
  | _ -> row.rhs.node.token

(* An index that every clause determines through its patterns, when the last
   argument of the first clause is absurd: its slot, and the constructor that
   each clause has there. *)
let heads_of_absurd_index e (p : Session.problem) (row : Session.row) slot
    variable =
  match (row.rest, p.rows) with
  | [ { Session.pattern = Session.P_absurd _; _ } ], _ :: _ :: _
    when variable = slot
         && Indices.direct_argument p slot
         && not (precomputed_cover e p slot) ->
      absurd_index e p slot
  | _ -> None

let rec compile ?(before_index = false) e (p : Session.problem) =
  let normalized, bounds = normalize e p in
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

and compile_normal ~before_index (e : Session.state) p row =
  match row.Session.active with
  | [] when row.rest <> [] || binds_hidden_arguments e p row ->
      introduce ~compile e p row
  | [] -> finish e p row
  | [ (Session.P_con _, slot) ] when row.rest <> [] && lazy_index e p slot ->
      introduce ~compile ~before_index:true e p row
  | active ->
      (* Reorder only the two split candidates. Keep the source order of
         fields when [normalize] specializes the rows in each branch. *)
      let active = if before_index then List.rev active else active in
      attempt_splits e p row active

(* Split at the first pattern of the row that decides its split, and try the
   next when its refinements can settle an earlier one. A later constructor
   pattern can supply a constraint even when its argument has yet to be
   introduced. *)
and attempt_splits (e : Session.state) (p : Session.problem) row active =
  (* Upstream tries the variables of the arguments that have yet to be
     introduced, then every variable again with partial covering allowed. *)
  let rec attempt ~partial ~skipped undecided = function
    | [] when skipped ->
        if has_pending_argument e p row && has_blocking_argument row then
          introduce ~compile e p row
        else attempt ~partial:true ~skipped:false None active
    | [] -> (
        match undecided with
        | Some _ when has_pending_argument e p row -> introduce ~compile e p row
        | Some (token, message) -> raise (Stuck_split (token, message))
        | None -> raise (Term.Internal "no split to attempt"))
    | (pattern, slot) :: rest -> (
        (match pattern with
        | Session.P_absurd token -> absurd_shadowing e p.ctx row token
        | _ -> ());
        match
          (Eval.force e.core (Context.slot_value e.core p.ctx slot), pattern)
        with
        | Term.VLit literal, Session.P_literal _ ->
            compile e { p with Session.rows = select_literal e p slot literal }
        | value, _
          when (not partial) && leaves_for_later e p row pattern value rest ->
            (* As upstream's [split'] without partial covering, leave this
               variable for a later one. *)
            attempt ~partial ~skipped:true undecided rest
        | value, _ -> (
            match split_pattern e p row pattern slot value with
            | tree -> tree
            | exception Undecided_split (token, message) ->
                let undecided =
                  if Option.is_some undecided then undecided
                  else Some (token, message)
                in
                attempt ~partial ~skipped undecided rest))
  in
  attempt ~partial:false ~skipped:false None active

(* Split at one pattern of the row, whose slot has the given value. *)
and split_pattern (e : Session.state) (p : Session.problem) row pattern slot
    value =
  let token = pattern_token row pattern in
  match (value, pattern) with
  | Term.VRigid (variable, []), Session.P_literal _ ->
      split_literal ~compile e p variable token
  | Term.VRigid (variable, []), Session.P_forced _ -> (
      match Eval.force e.core (Context.slot_type p.ctx variable) with
      | Term.VDef (data, _) when Term.eta_record e.core data ->
          split ~compile e p row variable false token
      | _ ->
          raise
            (Undecided_split (token, "the dotted constructor is not forced")))
  | Term.VRigid (variable, []), Session.P_con _ ->
      split_constructor e p row slot variable token
  | Term.VRigid (variable, []), _ ->
      split ~compile e p row variable (is_absurd pattern) token
  | Term.VDef _, Session.P_absurd _ when erased_field e p slot ->
      (* An irrelevant constructor field has no variable to split, but an
         absurd pattern only needs its type to be empty. Another split may
         still refine that type. *)
      absurd_field ~compile e p row slot token
  | other, _ ->
      Session.fail e token
        ("cannot match on " ^ Session.show e p.ctx other
       ^ ": it is not a variable or a constructor")

(* Split at a constructor pattern on a variable, or first at an index that
   the clauses' patterns determine. *)
and split_constructor e p row slot variable token =
  let split_index index select_rows =
    let compile ?before_index e (p : Session.problem) =
      let head = Option.map fst (Patterns.canonical e p.ctx index) in
      let rows =
        match head with None -> p.rows | Some head -> select_rows head p.rows
      in
      compile ?before_index e { p with rows }
    in
    split ~compile e p row index false token
  in
  match heads_of_absurd_index e p row slot variable with
  | Some (index, heads) ->
      (* Splitting preserves row order. Discard exactly the clauses whose
         inferred head conflicts. *)
      split_index index (fun head rows ->
          List.rev
            (List.fold_left2
               (fun kept row expected ->
                 Term.tick e.Session.core;
                 if head = expected then row :: kept else kept)
               [] rows heads))
  | None -> (
      let source = projection_source e p variable in
      let forced =
        if variable = slot && source = slot then Indices.forced_split e p slot
        else None
      in
      match forced with
      | None -> split ~compile ~source:slot e p row source false token
      | Some (index, expected) ->
          (* Only the first row forces this constructor. *)
          split_index index (fun head rows ->
              match rows with
              | _ :: rest when head <> expected -> rest
              | rows -> rows))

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

(* Whether the clause mode already decides how the body of a clause of [owner]
   is checked. *)
let has_own_mode e owner (node : Session.node) =
  match e.Session.clause_mode with
  | Session.Partial other
  | Session.Absurd_rest other
  | Session.Check_forced other
  | Session.Own_context (other, _)
    when other = owner ->
      true
  | Session.Uses_clause_functions { owner = other; helpers; _ }
    when other = owner ->
      List.mem_assq node helpers
  | _ -> false

(* Record metavariable solutions until a clause's leaf, so a left-hand side
   that fails alone leaves nothing behind. The body is checked without the
   trail: instance search only keeps what it found for termination when no
   trial can undo it. *)
type trial = {
  (* Keep the solutions so far. *)
  commit : unit -> unit;
  (* Forget everything since the trial began. *)
  rollback : unit -> unit;
}

let start_trial (e : Session.state) =
  let core = e.core in
  let outer_trail = core.Term.solution_trail in
  let count = core.meta_count and solved = core.solved in
  let postponed = core.postponed
  and depth = core.depth
  and origin = core.origin in
  let obligations = e.obligations
  and instances = e.instance_obligations
  and constructors = e.constructor_obligations in
  let is_over = ref false in
  let commit () =
    if not !is_over then (
      is_over := true;
      match outer_trail with
      | None -> core.solution_trail <- None
      | Some earlier ->
          core.solution_trail <-
            Some (Option.value core.solution_trail ~default:[] @ earlier))
  in
  let rollback () =
    Term.retract core (Option.value core.solution_trail ~default:[]) ~count;
    core.solved <- solved;
    core.postponed <- postponed;
    core.depth <- depth;
    core.origin <- origin;
    core.solution_trail <- outer_trail;
    is_over := true;
    e.obligations <- obligations;
    e.instance_obligations <- instances;
    e.constructor_obligations <- constructors
  in
  core.solution_trail <- Some [];
  { commit; rollback }

(* Check the body of one clause in the context of its own patterns, unless its
   left-hand side cannot be compiled alone. *)
let check_alone e (p : Session.problem) (row : Session.row) =
  let node = row.rhs.node in
  let used = node.used and outer = e.Session.clause_mode in
  let trial = start_trial e in
  let own =
    {
      Session.own_reached = false;
      Session.own_result = None;
      Session.own_commit = trial.commit;
    }
  in
  e.clause_mode <- Session.Own_context (p.owner, own);
  let restore () =
    (* Forget the left-hand side when the clause reached no leaf here.
       A split may have solved an instance that the case tree must
       search for again. *)
    if own.own_reached then trial.commit () else trial.rollback ();
    e.clause_mode <- outer;
    node.used <- used
  in
  match compile e { p with Session.rows = [ row ] } with
  | _ ->
      restore ();
      Option.map
        (fun checked ->
          {
            checked with
            Session.checked_base = p.ctx.Context.level;
            Session.checked_base_exposed = List.length p.exposed;
          })
        own.own_result
  | exception
      ( Session.Error _ | Stuck_split _ | Undecided_split _ | Term.Mismatch
      | Term.Internal _ )
    when not own.own_reached ->
      restore ();
      None
  | exception error ->
      restore ();
      raise error

(* How many clauses there are up to the last one that an earlier clause may
   refine. *)
let count_refined e rows =
  let rec count index found earlier = function
    | [] -> found
    | row :: rest ->
        let is_refined =
          List.exists (fun before -> may_refine e before row) earlier
        in
        let found = if is_refined then index + 1 else found in
        count (index + 1) found (row :: earlier) rest
  in
  count 0 0 [] rows

(* Agda checks each clause under its own patterns before it builds the
   case tree ([checkClause] before [coverageCheck]). Check each clause's
   body once in that context, in source order, so the splits of earlier
   clauses do not refine it and a later clause can use an earlier clause's
   named where module. A clause whose left-hand side cannot be compiled
   alone keeps leaf checking. Path endpoints are checked in the case tree,
   where earlier clauses can compute. *)
let own_contexts e (p : Session.problem) =
  let check (row : Session.row) =
    let node = row.rhs.node in
    let has_no_body =
      node.body = None && node.withs = [] && node.rewrites = []
      && row.rhs.rewrites = []
    in
    if has_own_mode e p.owner node || has_no_body then None
    else check_alone e p row
  in
  match p.rows with
  | [] | [ _ ] -> []
  | rows ->
      (* Only a clause that an earlier one may refine needs its own context
         first. The clauses before it are checked too, in order. *)
      List.filter_map check (Context.take (count_refined e rows) rows)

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
