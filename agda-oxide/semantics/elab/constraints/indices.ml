include Index_equations

let direct_argument (p : Session.problem) variable =
  match p.exposed with
  | latest :: _ ->
      variable = latest.Session.exposed_slot && variable = p.ctx.level - 1
  | [] -> false

(* The first clause of a binary operation can split its right input
   while the left is still a variable. The next clause can then match
   the preceding input. It is still in the owner's argument list, but
   its endpoints have to be substituted through the later refinement. *)
let preceding_argument (p : Session.problem) variable =
  match p.exposed with
  | latest :: earlier :: _ ->
      variable = earlier.Session.exposed_slot && variable < latest.exposed_slot
  | _ -> false

(* Restrict every earlier coordinate independently. A function path
   exposes its interval directly. A constructor coordinate stays inside
   an exposed argument, including a field of a pair or of a line. *)
let compatible_boundaries (e : Session.state) (p : Session.problem) variable =
  let exposed slot arg =
    Term.tick e.core;
    arg.Session.exposed_slot = slot
    || Session.mentions e p.ctx slot
         (Context.slot_value e.core p.ctx arg.exposed_slot)
  in
  match p.boundaries with
  | [] -> true
  (* A square in the first argument and a line in the second leave
     three independent coordinates when refining a field of that line. *)
  | [ _ ] | [ _; _ ] | [ _; _; _ ] -> (
      match p.exposed with
      | latest :: _
        when direct_argument p variable
             || preceding_argument p variable
             || variable > latest.Session.exposed_slot ->
          (* Each coordinate needs a witness, but they can come from
             different arguments. A function path can precede a pair
             whose first field has already introduced another line. *)
          List.for_all
            (fun boundary ->
              boundary.Session.abstracted_at = None
              && List.exists (exposed boundary.interval_slot) p.exposed)
            p.boundaries
      | _ -> false)
  | _ -> false

(* An ordinary line can apply a projected function field. Keep
   square corners restricted to unprojected fields. *)
let field_access ~corner = function
  | [] -> true
  | [ Term.EProj _ ] -> not corner
  | _ -> false

(* Check the same rigid boundary at declaration time and on a
   direct split. Coordinates start at [limit] and are never fields.
   A corner can map its argument through an earlier parameter. *)
let applied_field (e : Session.state) ~corner ~first ~limit slot arg =
  let field = function
    | Term.VRigid (k, []) -> first <= k && k < limit
    | _ -> false
  in
  first <= slot && slot < limit
  &&
  match arg with
  | Term.VRigid (param, (_ :: _ as args)) when corner && param < first ->
      List.for_all
        (function
          | Term.EApp v ->
              let v = Eval.force_operand e.core v in
              Term.tick e.core;
              field v
          | Term.EProj _ -> false)
        args
  | _ -> field arg

(* A corner inside a square family may only use the fields of the
   square itself, never applications, parameters or coordinates. *)
let square_fields (e : Session.state) ~first ~limit args =
  Eval.for_all_values e.core
    (fun arg ->
      Term.tick e.core;
      match Eval.force e.core arg with
      | Term.VRigid (slot, []) -> first <= slot && slot < limit
      | _ -> false)
    args

(* A moving side uses an earlier line at the fresh coordinate of
   the square, in either direction. *)
let line_side (e : Session.state) data ~first ~limit value =
  match Eval.path_constructor e.core (Eval.force e.core value) with
  | Some (id, point :: args, Eval.Line_faces _) -> (
      let line = Session.constructor_of e id in
      line.Term.datatype = data
      && List.compare_length_with args line.fields = 0
      && square_fields e ~first ~limit args
      &&
      match Eval.force e.core (Eval.force_operand e.core point) with
      | Term.VRigid (i, []) -> i = limit
      | point -> (
          match Eval.interval_view e.core point with
          | Eval.Interval_complement (Term.VRigid (i, [])) -> i = limit
          | _ -> false))
  | _ -> false

(* A split of a value of the datatype [data]. *)
type split = {
  e : Session.state;
  outer : Session.ctx;
  token : int;
  direct : bool;
  data : int;
  info : Term.datatype;
  parameters : Term.value list;
  indices : Term.value list;
}

(* One of its constructors, applied to variables for the fields. *)
type cell = {
  split : split;
  constructor : int;
  fields : int;
  ctx : Session.ctx;  (** The outer context, then the fields. *)
}

let refuse_path { e; token; _ } =
  Session.unsupported e token "pattern matching on higher inductive types"

let refine_indices split (inner : Session.ctx) value target =
  let { e; outer; data; info; parameters; indices; _ } = split in
  match Eval.force e.core target with
  | Term.VDef (id, spine) when id = data -> (
      let targets =
        Context.drop info.parameters (Session.arguments_of_spine e spine)
      in
      let equations = List.combine indices targets in
      match
        match equations with
        | [] -> Session.Unified inner
        | _ ->
            unify_telescope ~fresh:outer.level ~strict:false e inner ~flexible:0
              data parameters equations
      with
      | Session.Impossible -> Excluded
      | Session.Stuck reason | Session.Needs_generalization reason ->
          Undecided reason
      | Session.Unified ctx -> Refined (ctx, Session.refresh e ctx value))
  | _ -> raise (Term.Internal "indexed path target")

(* The point and every open cell must refine the same scrutinee.
   Open coordinates before refreshing the path, so its endpoint
   applications also see the substitution for the indices. *)
let refine_case { split; constructor; _ } (inner : Session.ctx) value target =
  let outcome =
    if split.info.indices = 0 then Refined (inner, value)
    else refine_indices split inner value target
  in
  (constructor, inner.level - split.outer.level, outcome)

(* Apply a path to a new coordinate. *)
let open_path { e; token; _ } (ctx : Session.ctx) value (level, family, x, y) =
  let apply =
    match Session.builtin e "PATHAPPLY" with
    | Some id -> id
    | None -> raise (Term.Internal "missing path application")
  in
  let point = Term.VRigid (ctx.level, []) in
  let ctx =
    Session.bind e ctx "" (Term.explicit "") (Session.interval_type e token)
  in
  let value =
    Eval.apply_global e.core apply [ level; family; x; y; value; point ]
  in
  (ctx, value, Eval.force e.core (Eval.apply e.core family point))

(* The cell is complete when its type is the datatype itself. *)
let finish_cell cell inner value = function
  | Term.VDef (id, _) as target when id = cell.split.data ->
      refine_case cell inner value target
  | _ -> refuse_path cell.split

let is_field { split; ctx; _ } = function
  | Term.VRigid (slot, []) -> slot >= split.outer.level && slot < ctx.level
  | _ -> false

let is_constant { split; fields; _ } = fields = 0 && split.parameters = []

(* A closed cell's faces have already been restricted to
   earlier constructors at declaration time. *)
let is_face cell value =
  (cell.split.direct && is_constant cell) || is_field cell value

(* Whether the split can restrict a line, or a [corner] of a square, to
   this end. *)
let is_endpoint cell ~corner value =
  let { split = { e; outer; direct; data; _ }; ctx; _ } = cell in
  let first = outer.level and limit = ctx.level in
  match Eval.observed e.core value with
  | Term.VCon (id, values) ->
      (direct || (not corner) || (is_constant cell && values = []))
      && (Session.constructor_of e id).Term.datatype = data
  (* A parameter mapping a field to a nullary constructor
     can specialize a previously checked square corner. *)
  | Term.VRigid (slot, [ Term.EApp { Term.operand_raw = Term.VCon (_, []) } ])
    when direct && corner ->
      first <= slot && slot < limit
  | Term.VRigid (slot, Term.EApp arg :: projections)
    when direct && field_access ~corner projections ->
      let arg = Eval.force_operand e.core arg in
      applied_field e ~corner ~first ~limit slot arg
  | value ->
      is_face cell value
      || (direct && corner && line_side e data ~first ~limit value)

(* Further faces come from fields or closed constant paths. *)
let rec split_cube cell inner value target =
  let e = cell.split.e in
  Term.tick e.core;
  match Session.path_type e target with
  | None -> finish_cell cell inner value target
  | Some ((_, _, x, y) as path) ->
      if not (is_face cell x && is_face cell y) then refuse_path cell.split;
      let inner, value, target = open_path cell.split inner value path in
      split_cube cell inner value target

(* A square: a line from [x] to [y] whose points are paths themselves. *)
let split_square cell inner value ~ends:(x, y) ((_, _, a, b) as side) =
  let split = cell.split in
  let info = split.info in
  let inner, value, target = open_path split inner value side in
  let finish () = finish_cell cell inner value target in
  match Session.path_type split.e target with
  | Some path
    when split.direct && cell.fields = 0 && split.parameters <> []
         && info.indices = 0 ->
      (* Fieldless cubes with parameters were checked against
         earlier constructors at declaration. Replay just the
         third coordinate and demand the datatype immediately.
         The split checks both boundaries of all three axes. *)
      let inner, value, target = open_path split inner value path in
      finish_cell cell inner value target
  | None
    when (not split.direct) && info.indices = 0
         && List.for_all (is_field cell) [ x; y; a; b ] ->
      (* A homogeneous square inside a constructor field.
         All four sides come from this split's own fields.
         Restricting either coordinate rebuilds the outer
         constructor before the owner checks that face. *)
      finish ()
  | higher
    when (split.direct || is_constant cell)
         && is_endpoint cell ~corner:true a
         && is_endpoint cell ~corner:true b -> (
      match higher with
      | None -> finish ()
      | Some _ ->
          if not (List.for_all (is_face cell) [ x; y; a; b ]) then
            refuse_path split;
          split_cube cell inner value target)
  | None when info.indices > 0 -> (
      (* A square above a different index contributes no
         boundaries to this split. Refuse every other outcome,
         including a blocked index comparison. *)
      match finish () with
      | (_, _, Excluded) as impossible -> impossible
      | _ -> refuse_path split)
  | _ -> refuse_path split

let split_path cell value ((_, _, x, y) as path) =
  let ({ e; direct; _ } as split) = cell.split in
  let inner, value, target = open_path split cell.ctx value path in
  match target with
  | Term.VPi (binder, domain, body) when direct ->
      let arg = Term.VRigid (inner.level, []) in
      let ctx = Session.bind e inner binder.name binder domain in
      finish_cell cell ctx
        (Eval.apply e.core value arg)
        (Eval.force e.core (Eval.instantiate e.core body arg))
  | _ -> (
      match Session.path_type e target with
      | Some side -> split_square cell inner value ~ends:(x, y) side
      | None ->
          if
            not
              (is_endpoint cell ~corner:false x
              && is_endpoint cell ~corner:false y)
          then refuse_path split;
          finish_cell cell inner value target)

(* Use the same point and path arguments to build a split and to
   replay its branches at the boundary of a function-valued field. *)
let path_cases (e : Session.state) (outer : Session.ctx) token ~direct data
    spine =
  let info = Term.datatype_info e.core data in
  let arguments = Session.arguments_of_spine e spine in
  let parameters, indices =
    if info.indices = 0 then (arguments, [])
    else
      ( Context.take info.parameters arguments,
        Context.drop info.parameters arguments )
  in
  let split = { e; outer; token; direct; data; info; parameters; indices } in
  let case constructor =
    let fields = (Session.constructor_of e constructor).fields in
    let ctx, values, result = open_constructor e outer constructor parameters in
    let value = Term.VCon (constructor, values) in
    let cell = { split; constructor; fields; ctx } in
    match Session.path_type e result with
    | None -> refine_case cell ctx value result
    | Some path -> split_path cell value path
  in
  Array.map case info.constructors

(* In erased cubical mode only split a live, direct argument of a
   datatype whose declaration checked single lines. Opening its fields
   preserves the binder quantities. A constructor erased as a whole
   would need its own branch modality. *)
let split_mode (e : Session.state) (p : Session.problem) variable data =
  match Options.cubical e.options with
  | `None -> false
  | `Full -> true
  | `Erased ->
      let binder = Context.slot_binder p.ctx variable in
      direct_argument p variable && p.boundaries = []
      && (not (binder.erased || binder.irrelevant))
      && Session.Ids.find_opt e.session.higher_inductive data = Some `Erased
      && (not (Session.Ids.mem e.session.erased data))
      && Array.for_all
           (fun c ->
             Term.tick e.core;
             not (Session.Ids.mem e.session.erased c))
           (Term.datatype_info e.core data).constructors

let refined_argument (e : Session.state) (p : Session.problem) variable =
  match p.exposed with
  | [] -> false
  | latest :: _ ->
      let preceding = preceding_argument p variable in
      (preceding || variable > latest.Session.exposed_slot)
      &&
      let value = Context.slot_value e.core p.ctx latest.exposed_slot in
      let refined =
        match value with
        | Term.VCon _ -> true
        | value -> (
            match Eval.path_constructor e.core value with
            | Some (_, _, Eval.Line_faces _) -> true
            | _ -> false)
      in
      refined && (preceding || Session.mentions e p.ctx variable value)

(* Split the newest argument, one of its fields or the preceding input.
   Keep the path application so that restricting an interval computes
   its face. Index unification and emptiness never use this split. *)
let recursive_path_cases (e : Session.state) (p : Session.problem) variable
    token =
  match Eval.force e.core (Context.slot_type p.ctx variable) with
  | Term.VDef (data, spine)
    when Session.Ids.mem e.session.higher_inductive data
         && split_mode e p variable data
         && compatible_boundaries e p variable
         && (direct_argument p variable || refined_argument e p variable) ->
      Some
        ( data,
          path_cases e p.ctx token
            ~direct:(direct_argument p variable)
            data spine )
  | _ -> None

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

(* A selected constructor can determine a hidden index even when a
   sibling is stuck on that same variable. In a following absurd clause
   the written constructor still needs a full split on the index. *)
let forced_split (e : Session.state) (p : Session.problem) variable =
  let exception Skip in
  try
    let ids, index =
      match (e.clause_mode, p.rows) with
      | ( Session.Complete,
          [
            { active = [ (Session.P_con (ids, _, _), slot) ]; rest = []; _ };
            {
              active = [ (Session.P_con _, index); (Session.P_absurd _, last) ];
              rest = [];
              _;
            };
          ] )
        when slot = variable && last = slot && index >= p.flexible
             && index < slot && direct_argument p slot ->
          (ids, index)
      | _ -> raise Skip
    in
    let binder = Context.slot_binder p.ctx index
    and proof = Context.slot_binder p.ctx variable in
    if
      e.instance_obligations <> []
      || Term.postponed e.core <> []
      || proof.visibility <> Term.Explicit
      || proof.erased || proof.irrelevant
      || binder.visibility <> Term.Implicit
      || binder.erased || binder.irrelevant
      || not (Context.slot_bound p.ctx index)
    then raise Skip;
    (match Context.slot_value e.core p.ctx index with
    | Term.VRigid (i, []) when i = index -> ()
    | _ -> raise Skip);
    let cases =
      match constructor_cases e p variable with
      | Some (_, cases) -> cases
      | None -> raise Skip
    in
    let selected = ref None and stuck = ref false in
    Array.iter
      (fun (id, _, result) ->
        Term.tick e.core;
        if
          List.exists
            (fun candidate ->
              Term.tick e.core;
              candidate = id)
            ids
        then
          match result with
          | Refined (ctx, _) when Option.is_none !selected ->
              selected := Some ctx
          | _ -> raise Skip
        else match result with Undecided _ -> stuck := true | _ -> ())
      cases;
    (* Require an actual case for the inferred head, so the first
       clause remains present for ordinary checking in that branch. *)
    let present head =
      match constructor_cases e p index with
      | None -> false
      | Some (data, cases) -> (
          match Session.datatype_of e data with
          | Some { Term.record = false; _ } ->
              Array.exists
                (fun (id, _, result) ->
                  Term.tick e.core;
                  id = head
                  && match result with Refined _ -> true | _ -> false)
                cases
          | _ -> false)
    in
    match !selected with
    | Some ctx when !stuck && not (Context.slot_bound ctx index) -> (
        match Eval.force e.core (Context.slot_value e.core ctx index) with
        | Term.VCon (head, fields)
          when List.exists
                 (fun cell ->
                   Term.tick e.core;
                   match Eval.force_operand e.core cell with
                   | Term.VRigid (i, []) -> i >= p.ctx.level
                   | _ -> false)
                 fields
               && present head ->
            Some (index, head)
        | _ -> None)
    | _ -> None
  with Skip -> None
