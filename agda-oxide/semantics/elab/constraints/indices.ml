include Index_equations
include Index_paths

(* Whether a constructor gives no value of the type it is tried for. Either
   its indices cannot be those of the type, or it is the constructor of a
   record with eta-equality one of whose fields has no value: a value of the
   record would give a value of that field. *)
let rec excluded ?(depth = 0) e (p : Session.problem) data (_, fields, outcome)
    =
  match outcome with
  | Excluded -> true
  | Undecided _ -> false
  | Refined (ctx, _) -> (
      match Session.datatype_of e data with
      | Some info when info.Term.record && info.eta ->
          (* An unfinished field search cannot refute an absurd pattern.
             A fieldless record needs no further descent. *)
          if depth >= 32 && fields > 0 then
            raise (Term.Resource_exhausted Term.Depth);
          let rec any slot =
            slot < p.ctx.level + fields
            && (uninhabited ~depth:(depth + 1) e { p with Session.ctx } slot
               || any (slot + 1))
          in
          any p.ctx.level
      | _ -> false)

and uninhabited ?(depth = 0) e (p : Session.problem) variable =
  let type_ = Context.slot_type p.ctx variable in
  (* A single possible or undecided constructor rules out emptiness.
     A proof of emptiness still examines every constructor. Splits use
     [cases_of_type] and retain all outcomes for the case tree. *)
  match
    with_cases e p.ctx ~flexible:0 type_ @@ fun data case constructors ->
    Array.for_all
      (fun constructor -> excluded ~depth e p data (case constructor))
      constructors
  with
  | None -> is_one_empty e type_
  | Some result -> result

(* A clause that matches [ids] at [slot] before an absurd clause on it, whose
   other pattern is a constructor for the hidden [index] of its type. *)
let absurd_after_constructor (p : Session.problem) slot =
  match p.rows with
  | [
   { active = [ (Session.P_con (ids, _, _), first) ]; rest = []; _ };
   {
     active = [ (Session.P_con _, index); (Session.P_absurd _, last) ];
     rest = [];
     _;
   };
  ]
    when first = slot && last = slot && index >= p.flexible && index < slot ->
      Some (ids, index)
  | _ -> None

(* Whether the index is a hidden variable that only this split can fix. *)
let is_hidden_index (e : Session.state) (p : Session.problem) ~index slot =
  let binder = Context.slot_binder p.ctx index in
  let proof = Context.slot_binder p.ctx slot in
  e.instance_obligations = []
  && Term.postponed e.core = []
  && proof.visibility = Term.Explicit
  && binder.visibility = Term.Implicit
  && Index_dependencies.relevant_slot p.ctx slot
  && Index_dependencies.relevant_slot p.ctx index
  && Context.slot_bound p.ctx index
  &&
  match Context.slot_value e.core p.ctx index with
  | Term.VRigid (level, []) -> level = index
  | _ -> false

(* The context of the one selected constructor that applies, when some other
   constructor is undecided. *)
let selected_context (e : Session.state) ids cases =
  let is_selected id =
    List.exists
      (fun candidate ->
        Term.tick e.core;
        candidate = id)
      ids
  in
  let rec select index selected ~stuck =
    if index = Array.length cases then if stuck then selected else None
    else (
      Term.tick e.core;
      let id, _, outcome = cases.(index) in
      let next = select (index + 1) in
      if is_selected id then
        match outcome with
        | Refined (ctx, _) when Option.is_none selected ->
            next (Some ctx) ~stuck
        | _ -> None
      else
        match outcome with
        | Undecided _ -> next selected ~stuck:true
        | Excluded | Refined _ -> next selected ~stuck)
  in
  select 0 None ~stuck:false

(* Require an actual case for the inferred head, so the first
   clause remains present for ordinary checking in that branch. *)
let has_case (e : Session.state) p slot head =
  let is_case (id, _, outcome) =
    Term.tick e.core;
    id = head && match outcome with Refined _ -> true | _ -> false
  in
  match constructor_cases e p slot with
  | None -> false
  | Some (data, cases) -> (
      match Session.datatype_of e data with
      | Some { Term.record = false; _ } -> Array.exists is_case cases
      | _ -> false)

(* The constructor that a split gives the index, over one of the new
   fields. *)
let forced_head (e : Session.state) (p : Session.problem) ctx index =
  let is_new_field operand =
    Term.tick e.core;
    match Eval.force_operand e.core operand with
    | Term.VRigid (level, []) -> level >= p.ctx.level
    | _ -> false
  in
  if Context.slot_bound ctx index then None
  else
    match Eval.force e.core (Context.slot_value e.core ctx index) with
    | Term.VCon (head, fields) when List.exists is_new_field fields -> Some head
    | _ -> None

(* A selected constructor can determine a hidden index even when a
   sibling is stuck on that same variable. In a following absurd clause
   the written constructor still needs a full split on the index. *)
let forced_split (e : Session.state) (p : Session.problem) variable =
  let ( let* ) = Option.bind in
  let require condition = if condition then Some () else None in
  let* () = require (e.clause_mode = Session.Complete) in
  let* ids, index = absurd_after_constructor p variable in
  let* () =
    require (direct_argument p variable && is_hidden_index e p ~index variable)
  in
  let* _, cases = constructor_cases e p variable in
  let* ctx = selected_context e ids cases in
  let* head = forced_head e p ctx index in
  let* () = require (has_case e p index head) in
  Some (index, head)
