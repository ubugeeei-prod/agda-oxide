module Visits = Metas_erasure_visits
module Names = Metas_erasure_names

type erasure_position = Visits.position = Strong | Weak | Undetermined
type erasure_check = Usable | Waiting | Erasure_constraint

let needs_erasure_check obligation =
  obligation.Session.obligation_mode = Session.Run_time_with_erasure

let weaken = function Strong -> Weak | position -> position

(* The position of an argument or a domain bound by [binder]. *)
let under (binder : Term.binder) position =
  if binder.irrelevant then weaken position else position

(* Check the quantity of heads in an inferred solution. Explicit arguments
   are checked during elaboration, but inferred arguments can come from
   unification with a type, where erased names can appear freely. *)
exception Erased_head
exception Erased_variable

(* One check of a solution. The store is fixed and the status only becomes
   more restrictive, so completed visits can be reused within it. *)
type walk = {
  e : Session.state;
  core : Term.t;
  index : bool;  (** The solution is an index of a type family. *)
  outer : int;  (** The level of the context the check starts in. *)
  openings : Visits.openings;
  visits : Visits.visits;
  mutable visited : int;
  (* The lowest local slot read by a completed visit. At equal depths
     sibling scopes differ only in slots introduced since entry. A hit must
     propagate its reads to all enclosing visits. *)
  mutable lowest : int;
  mutable status : erasure_check;
}

let read_slot walk slot = walk.lowest <- min walk.lowest slot
let wait walk = if walk.status = Usable then walk.status <- Waiting

let name walk ~position id =
  if Session.Ids.mem walk.e.session.erased id then
    match position with
    | Strong -> raise Erased_head
    | Weak -> walk.status <- Erasure_constraint
    | Undetermined -> wait walk

(* A run-time hole already has a pending quantity check. *)
let is_checked_hole (e : Session.state) meta =
  List.exists
    (fun obligation ->
      needs_erasure_check obligation
      &&
      match obligation.Session.obligation_meta with
      | Term.VFlex (id, _) -> id = meta
      | _ -> false)
    e.obligations

let rec check walk ctx ~position expected value =
  let core = walk.core in
  Term.tick core;
  Term.enter core;
  let value = Eval.force core value in
  walk.visited <- walk.visited + 1;
  if walk.visited < 1024 || core.operand_capture <> None then
    descend walk ctx ~position expected value
  else check_shared walk ctx ~position expected value;
  Term.restore_depth core (Term.depth core - 1)

(* A solution is a graph. Constructors and lambdas also inspect the
   expected type. *)
and check_shared walk ctx ~position expected value =
  let target =
    match value with Term.VCon _ | Term.VLam _ -> expected | _ -> None
  in
  (* Protect completed branches from collisions before admitting
     cheap lambda openings. The two tables have different costs. *)
  let wide = walk.visited >= 16384 in
  let bucket = Visits.bucket walk.visits ~wide value in
  let known = Visits.find walk.visits bucket ~wide ctx position target value in
  if known >= 0 then read_slot walk known
  else
    let before = walk.visited and enclosing = walk.lowest in
    walk.lowest <- max_int;
    descend walk ctx ~position expected value;
    (* A binder opened by this visit belongs to its own subterm. *)
    let lowest = if walk.lowest < ctx.level then walk.lowest else max_int in
    walk.lowest <- min enclosing lowest;
    let costly = walk.visited - before >= 128 in
    Visits.add walk.visits bucket ~wide ~costly
      { scope = ctx; position; target; value; lowest }

and descend walk ctx ~position expected value =
  let core = walk.core in
  match value with
  | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
  | Term.VDef (id, _) when id = Term.erased -> ()
  | Term.VDef (id, spine) ->
      name walk ~position id;
      let global = Term.global core id in
      let position =
        match global.Term.definition with
        | Term.Datatype _ -> position
        | _ -> weaken position
      in
      check_spine walk ctx ~position
        (Term.VDef (id, []))
        (Some global.type_value) (List.rev spine)
  | Term.VBlocked (id, spine, blocker) ->
      let position = if blocker = Term.rigid then position else Undetermined in
      name walk ~position id;
      check_spine walk ctx ~position:(weaken position)
        (Term.VBlocked (id, [], blocker))
        (Some (Term.global core id).Term.type_value) (List.rev spine)
  | Term.VCon (id, fields) ->
      name walk ~position id;
      check_constructor walk ctx ~position expected value id fields
  | Term.VRigid (level, spine) ->
      if level >= walk.outer then read_slot walk level;
      let type_ =
        if level >= 0 && level < ctx.Context.level then (
          if (Context.slot_binder ctx level).Term.erased then
            raise Erased_variable;
          Some (Context.slot_type ctx level))
        else None
      in
      check_spine walk ctx ~position:(weaken position)
        (Term.VRigid (level, []))
        type_ (List.rev spine)
  | Term.VLam (binder, closure) ->
      check_lambda walk ctx ~position expected binder closure
  | Term.VPi (binder, domain, closure) ->
      check_function_type walk ctx ~position binder domain closure
  | Term.VFlex (meta, spine) ->
      (* Check the actual arguments of a run-time hole here and leave the
         solution to its original obligation. A compile-time hole has no
         such guard. *)
      if walk.index && is_checked_hole walk.e meta then
        check_spine walk ctx ~position
          (Term.VFlex (meta, []))
          None (List.rev spine)
      else if not (Term.meta_frozen core meta) then wait walk
  | Term.VSort
      (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
      check walk ctx ~position None level
  | Term.VLevel (_, atoms) ->
      List.iter (fun (atom, _) -> check walk ctx ~position None atom) atoms
  | Term.VSort _ | Term.VLit _ -> ()

and check_lambda walk ctx ~position expected binder closure =
  let core = walk.core in
  let domain, body_type =
    match Option.map (Eval.force core) expected with
    | Some (Term.VPi (_, domain, body)) ->
        (domain, Some (Eval.instantiate core body (Term.VRigid (ctx.level, []))))
    | _ -> (Term.VDef (Term.erased, []), None)
  in
  let body =
    Visits.open_body ~sharing:(walk.visited >= 65536) core walk.openings
      ctx.level closure
  in
  check walk
    (Session.bind walk.e ctx binder.Term.name binder domain)
    ~position body_type body

and check_function_type walk ctx ~position binder domain closure =
  if not binder.Term.erased then
    check walk ctx ~position:(under binder position) None domain;
  let body = Eval.instantiate walk.core closure (Term.VRigid (ctx.level, [])) in
  (* The codomain may depend on its own erased input. It remains
     part of the inferred type, so erased names captured from the
     surrounding context must still pass the ordinary checks. *)
  let local =
    if binder.erased then { binder with erased = false } else binder
  in
  check walk
    (Session.bind walk.e ctx binder.name local domain)
    ~position None body

and check_constructor walk ctx ~position expected value id fields =
  let { e; core; _ } = walk in
  let info = Session.constructor_of e id in
  let signature = (Term.global core id).Term.type_value in
  let check_fields type_ =
    check_spine walk ctx ~position
      (Term.VCon (id, []))
      (Some type_)
      (List.rev_map (fun field -> Term.EApp field) fields)
  in
  if info.Term.parameters = 0 then check_fields signature
  else
    match Option.map (Eval.force core) expected with
    | Some (Term.VPi (binder, domain, closure))
      when List.compare_length_with fields info.fields < 0 ->
        (* Eta-expand a partial constructor under the expected
           binder. Its result exposes the parameters needed to
           check the quantities of the already supplied fields. *)
        let x = Term.VRigid (ctx.Context.level, []) in
        check walk
          (Session.bind e ctx binder.name binder domain)
          ~position
          (Some (Eval.instantiate core closure x))
          (Eval.apply core value x)
    | Some (Term.VDef (data, spine)) when data = info.datatype ->
        check_fields
          (List.fold_left (Session.instantiate_pi e) signature
             (Context.take info.parameters (Session.arguments_of_spine e spine)))
    | _ ->
        check_runtime_fields walk ctx info.parameters
          (Term.global core id).type_ (List.rev fields)

(* Under an unsolved family we may not know the field types, but the
   declared telescope still determines their quantities. Check all runtime
   fields after the [skip] parameters. *)
and check_runtime_fields walk ctx skip type_ fields =
  let check_field field =
    check walk ctx ~position:Undetermined None
      (Eval.force_operand walk.core field)
  in
  Term.tick walk.core;
  match (fields, type_) with
  | [], _ -> ()
  | _, Term.Pi (_, _, body) when skip > 0 ->
      check_runtime_fields walk ctx (skip - 1) body fields
  | field :: rest, Term.Pi (binder, _, body) ->
      if not binder.erased then check_field field;
      check_runtime_fields walk ctx 0 body rest
  | _ -> List.iter check_field fields

and check_spine walk ctx ~position head type_ = function
  | [] -> ()
  | Term.EApp argument :: rest -> (
      let core = walk.core in
      let argument = Eval.force_operand core argument in
      Term.tick core;
      match Option.map (Eval.force core) type_ with
      | Some (Term.VPi (binder, domain, codomain)) ->
          if not binder.Term.erased then
            check walk ctx ~position:(under binder position) (Some domain)
              argument;
          if rest <> [] then
            check_spine walk ctx ~position
              (Eval.apply core head argument)
              (Some (Eval.instantiate core codomain argument))
              rest
      | _ ->
          check walk ctx ~position:Undetermined None argument;
          check_spine walk ctx ~position head None rest)
  | (Term.EProj (_, projection) as field) :: rest ->
      Term.tick walk.core;
      name walk ~position projection;
      if rest <> [] then
        let type_ =
          Option.bind type_ (fun type_ ->
              Session.spine_type walk.e type_ head [ field ])
        in
        check_spine walk ctx ~position
          (Eval.apply_elim walk.core head field)
          type_ rest

let check_solution ~index (e : Session.state) ctx position expected solution =
  let core = e.core in
  let depth = Term.depth core in
  let walk =
    {
      e;
      core;
      index;
      outer = ctx.Context.level;
      openings = ref [||];
      visits = ref [||];
      visited = 0;
      lowest = max_int;
      status = Usable;
    }
  in
  Fun.protect
    ~finally:(fun () -> Term.restore_depth core depth)
    (fun () -> check walk ctx ~position (Some expected) solution);
  walk.status

(* Most solutions mention nothing erased. Only the others need the types that
   tell which positions exist at run time. *)
let solution_erasure ~index e ctx position expected solution =
  if Names.all_runtime e ctx solution then Usable
  else check_solution ~index e ctx position expected solution

(* A partial definition can mention erased locals even when its body
   uses none of them. Try one more argument beneath a short lambda
   prefix. Only replace an unrestricted solution in its original
   context, after checking conversion and the new body's quantity. *)
let reduce_partial_solution (e : Session.state) obligation position solution =
  let st = e.core and ctx = obligation.Session.obligation_ctx in
  let rec expand id level expected value =
    Term.tick st;
    match Eval.force st expected with
    | Term.VPi (binder, _, body) -> (
        let point = Term.VRigid (level, []) in
        match Eval.force st value with
        | Term.VLam (arg, closure) when level - ctx.level < 8 ->
            Term.Lam
              ( arg,
                expand id (level + 1)
                  (Eval.instantiate st body point)
                  (Eval.instantiate st closure point) )
        | Term.VDef (fn, _) as head
          when fn >= 0
               && fn < st.scope.completed_globals
               && not (Session.Ids.mem e.session.erased fn) -> (
            match (Term.global st fn).definition with
            | Term.Function { tree = Some _; builtin = None; _ } ->
                let result = Eval.force st (Eval.apply st head point) in
                Term.Lam (binder, Rename.rename_full st id (level + 1) result)
            | _ -> raise Exit)
        | _ -> raise Exit)
    | _ -> raise Exit
  in
  match obligation.obligation_meta with
  | Term.VFlex (id, spine)
    when Term.meta_solved st id
         && (not (Term.meta_frozen st id || st.metas.(id).kept))
         && st.operand_capture = None && st.solution_trail = None
         && (not (Eval.rewriting_active st))
         && Rename.full_context ctx.level (Eval.observed_spine st spine) -> (
      let depth = Term.depth st in
      try
        let ty = obligation.obligation_type in
        let body = expand id ctx.level ty solution in
        let candidate = Session.eval e ctx body in
        solution_erasure ~index:false e ctx position ty candidate = Usable
        && Unify.convertible st ctx.level candidate solution
        && Unify.install st id ctx.level body
      with Exit | Erased_variable | Erased_head ->
        Term.restore_depth st depth;
        false)
  | _ -> false

let check_runtime_solution e obligation solution =
  let ctx = obligation.Session.obligation_ctx in
  let position = if obligation.obligation_irrelevant then Weak else Strong in
  try
    solution_erasure ~index:false e ctx position obligation.obligation_type
      solution
  with
  | Erased_variable
  when reduce_partial_solution e obligation position solution
  ->
    Usable

let usable_index_solution ?expected e ctx slot value =
  e.Session.compile_time > 0
  || (not (Options.erasure e.options))
  || (Context.slot_binder ctx slot).Term.erased
  ||
  try
    let type_ =
      match expected with Some t -> t | None -> Context.slot_type ctx slot
    in
    solution_erasure ~index:true e ctx Strong type_ value = Usable
  with Erased_head | Erased_variable -> false
