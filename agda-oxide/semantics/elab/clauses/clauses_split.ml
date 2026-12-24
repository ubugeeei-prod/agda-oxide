module Branches = Clauses_branches
module Elimination = Clauses_proof_elimination
module Refinement = Clauses_refinement

exception Undecided_split = Clauses_proof_elimination.Undecided_split

(* A constructor or absurd pattern to split at. The pattern at [token] stands
   in [row], for the value at the slot [variable]. *)
type t = {
  state : Session.state;
  problem : Session.problem;
  row : Session.row;
  variable : int;
  (* The slot of the pattern itself, if an equation identified it with
     [variable]. *)
  source : int option;
  absurd : bool;
  token : int;
  (* The value is erased here, so only a match without a choice can use
     it. *)
  erased : bool;
}

(* The datatype to split, and the outcome for each of its constructors. *)
type datatype = {
  id : int;
  cases : (int * int * Indices.outcome) array;
  (* Refining an index can change the types of earlier values. *)
  indexed : bool;
}

let slot_type (p : Session.problem) slot = Context.slot_type p.ctx slot

(* An index equation can identify a fresh field with a captured variable. The
   pattern belongs to that field. Keep the captured slot as the discriminant
   and refresh its dependents later. *)
let is_local_field e (p : Session.problem) variable = function
  | Some slot when slot >= p.flexible && Elimination.aliases e p variable slot
    ->
      let binder = Context.slot_binder p.ctx slot in
      not (binder.Term.irrelevant || binder.erased)
  | _ -> false

(* Whether the value can be matched on here at all. Settle what its type
   still waits for first. *)
let check_scrutinee (e : Session.state) (p : Session.problem) ~source ~absurd
    variable token =
  if variable < p.flexible && not (is_local_field e p variable source) then
    Session.fail e token
      "cannot match on a variable that is bound outside this definition";
  if e.instance_obligations <> [] then
    Elimination.resolve_split_domain e (slot_type p variable);
  if
    e.defer_local_types
    && Option.is_none e.postponed_definitions
    && Term.postponed e.core <> []
  then Elimination.retry_projected_domain e (slot_type p variable);
  (* Under an irrelevant field nothing is used relevantly, so an irrelevant
     argument may be matched there as any other. A proof follows the rule
     for Prop below instead. *)
  if
    (Context.slot_binder p.ctx variable).Term.irrelevant && (not absurd)
    && e.erasing = 0
    && not (Session.proposition e p.ctx (slot_type p variable))
  then Session.fail e token "cannot match on an irrelevant argument"

let global_name split id =
  Term.short_name (Term.global split.state.core id).Term.name

let refuse split message = Session.fail split.state split.token message
let undecided split message = raise (Undecided_split (split.token, message))

let find_cases split =
  let { state = e; problem = p; variable; _ } = split in
  match Indices.constructor_cases e p variable with
  | None when not (split.absurd || split.erased) ->
      Indices.recursive_path_cases e p variable split.token
  | cases -> cases

let refuse_type { state = e; problem = p; variable; token; _ } =
  let type_ = slot_type p variable in
  let message =
    "cannot match on a value of type " ^ Session.show e p.ctx type_
    ^ ": it is not a defined datatype"
  in
  match Eval.force e.core type_ with
  | Term.VDef (data, _) when Session.Ids.mem e.session.higher_inductive data ->
      Session.unsupported e token "pattern matching on higher inductive types"
  (* A type that a stuck call computes, such as [Levels n], may become a
     datatype once another split refines [n]. *)
  | Term.VBlocked _ | Term.VFlex _ -> raise (Undecided_split (token, message))
  | _ -> Session.fail e token message

(* As upstream: a proof can only decide another proof. Matching on its
   constructors for a value in Set would tell apart proofs that are all
   equal. A record in Prop has only proofs to give, unless it is
   inductive. *)
let tells_proofs_apart { state = e; problem = p; _ } id =
  (match Session.datatype_of e id with
  | Some { Term.record = true; _ } ->
      Session.Ids.mem e.session.inductive_records id
  | _ -> true)
  && Elimination.proposition_datatype e id
  && not (Session.proposition e p.ctx p.target)

let check_datatype split id =
  let { state = e; problem = p; variable; token; absurd; _ } = split in
  if (Term.global e.core id).Term.sealed then
    refuse split ("cannot split on abstract data type " ^ global_name split id);
  if Session.Ids.mem e.session.coinductive id then
    refuse split "pattern matching on coinductive types is not allowed";
  (* An absurd pattern leaves no case to tell apart. *)
  if not absurd then (
    if tells_proofs_apart split id then
      refuse split
        "cannot split on a datatype in Prop unless the target is in Prop";
    if Session.Ids.mem e.session.unmatchable id then
      refuse split
        ("cannot match on the record " ^ global_name split id
       ^ ": it has no eta-equality and no pattern directive");
    Elimination.check_fibrant_split e p variable id token)

(* When checking one clause before coverage, an unrelated constructor need
   not match the still-general indices. The complete case tree must still
   decide every branch, including these siblings. *)
let is_unrelated split id constructor =
  let { state = e; problem = p; row; variable; token; _ } = split in
  let names_another slot = function
    | Session.P_con (constructors, _, at), target ->
        target = slot && at = token && not (List.mem constructor constructors)
    | _ -> false
  in
  match (e.clause_mode, split.source, p.rows) with
  | Session.Own_context (owner, _), Some slot, [ only ]
    when owner = p.owner && slot = variable && only == row
         && (not (split.absurd || split.erased))
         && not (Session.Ids.mem e.session.higher_inductive id) ->
      List.exists (names_another slot) row.active
  | _ -> false

(* Decide every required constructor before compiling a branch. *)
let check_decided split { id; cases; _ } =
  Array.iter
    (fun ((constructor, _, outcome) as case) ->
      match outcome with
      | Indices.Undecided _ when is_unrelated split id constructor -> ()
      | Indices.Undecided reason ->
          undecided split
            (Printf.sprintf
               "cannot decide whether the constructor %s applies: %s"
               (global_name split constructor)
               reason)
      | Indices.Refined _
        when split.absurd
             && not (Indices.excluded split.state split.problem id case) ->
          undecided split
            (Printf.sprintf
               "this pattern is not absurd: the constructor %s applies"
               (global_name split constructor))
      | Indices.Refined _ | Indices.Excluded -> ())
    cases

(* The equations between path constructors and the values at their faces, as
   the boundaries that the branch must meet. [points] are the branches
   compiled so far. *)
let path_boundaries split datatype points ctx fields value =
  let { state = e; problem = p; variable; token; _ } = split in
  let is_direct = Indices.direct_argument p variable in
  let call env =
    Elimination.boundary_call e p token datatype.id points variable env
  in
  let recursive_call env =
    Eval.apply_global e.core p.owner (Elimination.owner_arguments e p env)
  in
  let boundary call slot =
    Elimination.recursive_boundary e p ctx fields slot call
  in
  let fresh_interval = function
    | Term.VRigid (slot, []) -> slot
    | _ -> raise (Term.Internal "path split without a fresh interval")
  in
  match Eval.path_constructor e.core value with
  | None -> p.boundaries
  | Some (id, _, Eval.Higher_faces coordinates) ->
      let is_point = (Session.constructor_of e id).Term.fields = 0 in
      let boundary = boundary (if is_point then call else recursive_call) in
      List.fold_left
        (fun boundaries coordinate ->
          boundary (fresh_interval coordinate.Term.operand_raw) :: boundaries)
        p.boundaries
        (List.rev (Eval.observed_fields e.core coordinates))
  | Some (_, _, Eval.Square_faces (i, j)) ->
      let i = fresh_interval i and j = fresh_interval j in
      let second = boundary call j in
      boundary call i :: second :: p.boundaries
  | Some (_, _, Eval.Line_faces (interval, left, right)) when is_direct ->
      let slot = fresh_interval interval in
      let endpoint point =
        call ({ Term.operand_raw = point } :: List.tl p.ctx.env)
      in
      Elimination.path_boundary slot (endpoint left) (endpoint right)
      :: p.boundaries
  | Some (_, _, Eval.Line_faces (interval, Term.VCon _, Term.VCon _)) ->
      boundary call (fresh_interval interval) :: p.boundaries
  | Some (_, _, Eval.Line_faces (interval, _, _)) ->
      boundary recursive_call (fresh_interval interval) :: p.boundaries

(* The context of a branch, where the split value is [value]. *)
let branch_context split ~indexed ~fields ctx value =
  let { state = e; problem = p; variable; _ } = split in
  (* What a match on an erased argument binds is erased too. *)
  let ctx = if split.erased then Context.erase_from p.ctx.level ctx else ctx in
  let ctx =
    if (Context.slot_binder p.ctx variable).Term.flat then
      Context.flatten_from p.ctx.level ctx
    else ctx
  in
  (* A first direct split without index equations opens the fields from
     parameters predating the argument. No type in that telescope can mention
     the new slot. *)
  let fresh =
    (not indexed) && fields > 0 && variable = p.flexible
    && Indices.direct_argument p variable
  in
  Context.refine e.core ctx ~fresh ~flexible:(min p.flexible variable) variable
    value

(* While the branch of a path constructor is compiled, calls at its faces run
   the branches of the points. *)
let with_points (e : Session.state) points compile =
  let previous = e.point_split in
  e.point_split <- Some points;
  Fun.protect ~finally:(fun () -> e.point_split <- previous) compile

let compile_branch ~(compile : Branches.compiler) split datatype points fields
    ctx value =
  let { state = e; problem = p; row; variable; token; _ } = split in
  let { id; indexed; _ } = datatype in
  let ctx = branch_context split ~indexed ~fields ctx value in
  let target = Elimination.refresh_target e ctx p.target in
  if indexed then
    Elimination.check_indexed_motive e row token p.ctx p.target ctx target;
  let rows =
    match Session.datatype_of e id with
    (* Agda splits a record with eta lazily. *)
    | Some { Term.record = true; eta = true; _ } -> p.rows
    | _ -> Elimination.mark_inexact e p.ctx variable p.rows
  in
  let boundaries = path_boundaries split datatype points ctx fields value in
  let compile () = compile e { p with Session.ctx; target; rows; boundaries } in
  if
    boundaries != p.boundaries && (not indexed)
    && Indices.direct_argument p variable
    && p.ctx.level = p.flexible + List.length p.exposed
  then
    with_points e
      { Session.owner_id = p.owner; data_id = id; arity = p.ctx.level; points }
      compile
  else compile ()

(* The branch of each constructor, and what matching it determines about the
   earlier slots, if anything. *)
let compile_branches ~compile split ({ id; cases; indexed } as datatype) =
  let { state = e; problem = p; variable; _ } = split in
  let count = Array.length cases in
  let points =
    if Session.Ids.mem e.session.higher_inductive id then Array.make count None
    else [||]
  in
  let refinements = ref None in
  let note_refinements ordinal (ctx : Session.ctx) =
    match
      Clauses_index_refinements.index_refinements e p.ctx
        (ctx.level - 1 - variable)
        ctx
    with
    | [] -> ()
    | found ->
        let table =
          match !refinements with
          | Some table -> table
          | None -> Array.make count []
        in
        table.(ordinal) <- found;
        refinements := Some table
  in
  let branch ordinal =
    match cases.(ordinal) with
    | _, _, (Indices.Excluded | Indices.Undecided _) -> None
    | _ when split.absurd -> None
    | _, fields, Indices.Refined (ctx, value) ->
        if indexed then note_refinements ordinal ctx;
        let tree =
          compile_branch ~compile split datatype points fields ctx value
        in
        let branch = Some (fields, tree) in
        if Array.length points > 0 then points.(ordinal) <- branch;
        branch
  in
  let branches = Iarray.init count branch in
  (branches, Option.map Iarray.of_array !refinements)

let split_datatype ~compile split id cases =
  let { state = e; problem = p; row; variable; token; absurd; _ } = split in
  check_datatype split id;
  let indexed =
    match Session.datatype_of e id with
    | Some { Term.indices; _ } -> indices > 0 && not absurd
    | None -> false
  in
  let datatype = { id; cases; indexed } in
  check_decided split datatype;
  if split.erased then Refinement.erased_match_cases e p variable token id cases;
  if indexed then Elimination.check_prop_transport e p row variable id cases;
  let branches, index_refinements = compile_branches ~compile split datatype in
  if absurd then Branches.other_absurd_patterns ~compile e p row token;
  Term.Split { slot = variable; data = id; branches; index_refinements }

(* Split the problem at the constructor or absurd pattern at [token]. *)
let split ~compile ?source (e : Session.state) (p : Session.problem) row
    variable absurd token =
  if absurd then Branches.absurd_clause e p row token;
  check_scrutinee e p ~source ~absurd variable token;
  let erased =
    (Context.slot_binder p.ctx variable).Term.erased && (not absurd)
    && e.compile_time = 0
    && not (Elimination.erased_split e p variable)
  in
  let split =
    { state = e; problem = p; row; variable; source; absurd; token; erased }
  in
  let flat = (Context.slot_binder p.ctx variable).Term.flat in
  if flat then Refinement.require_flat_split e p.ctx variable token;
  match Session.flat_equations e flat (fun () -> find_cases split) with
  | Some (id, cases) -> split_datatype ~compile split id cases
  | None when absurd && Indices.is_one_empty e (slot_type p variable) ->
      Branches.other_absurd_patterns ~compile e p row token;
      Term.Unreachable
  | None -> refuse_type split
