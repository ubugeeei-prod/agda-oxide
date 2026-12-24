module Headers = Datatype_headers
module Faces = Datatype_faces

(* The datatype being defined. [outer] is the context its declaration stands
   in, and [parameters] extends it with the datatype's parameters. *)
type datatype = {
  state : Session.state;
  id : int;
  name : int;
  info : Term.datatype;
  outer : Session.ctx;
  parameters : Session.ctx;
  sort : Term.vsort;
}

(* A constructor whose result is checked. Its fields are the slots from the
   parameters up to [limit], and [origin] is where its type is written. *)
type constructor = {
  datatype : datatype;
  token : int;
  origin : int;
  limit : int;
}

let first_field constructor = constructor.datatype.parameters.level
let has_indices constructor = constructor.datatype.info.indices > 0

(* A higher inductive type: a constructor whose type names an earlier
   constructor, or builds a path. *)
let refuse_higher_inductive (e : Session.state) token =
  Session.unsupported e token "higher inductive types (path constructors)"

let refuse constructor =
  refuse_higher_inductive constructor.datatype.state constructor.token

(* Compare the arguments of the target with the declared parameters. The
   result fixes any omitted datatype parameters. *)
let check_parameters { datatype; origin; _ } level spine =
  let e = datatype.state in
  let fixes argument parameter =
    if Options.cumulativity e.options then
      try
        Unify.equate e.core level argument parameter;
        true
      with Term.Mismatch -> false
    else Unify.try_equate e.core level argument parameter
  in
  List.iteri
    (fun slot argument ->
      if slot < datatype.info.parameters then
        let parameter = Context.slot_value e.core datatype.parameters slot in
        if
          not
            (Unify.convertible e.core level argument parameter
            || fixes argument parameter)
        then
          Session.fail e origin
            "a constructor must target its datatype applied to the declared \
             parameters")
    (Session.arguments_of_spine e spine)

let is_field constructor = function
  | Term.VRigid (slot, []) ->
      slot >= first_field constructor && slot < constructor.limit
  | _ -> false

(* An edge that positivity can inspect: a saturated earlier point, a field, a
   field applied to fields, or an earlier line at a fixed coordinate.
   Positivity inspects the outer edges separately. Keep the corners inside
   the family to saturated points and rigid applications of fields. *)
let is_edge ~corner constructor value =
  let { state = e; id; _ } = constructor.datatype in
  let first = first_field constructor and limit = constructor.limit in
  let rec visit pending value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VCon (point, fields) -> (
        let info = Session.constructor_of e point in
        info.Term.datatype = id
        && List.compare_length_with fields info.fields = 0
        &&
        match fields with
        | _ when not corner -> true
        | [ child ] -> visit pending (Eval.force_operand e.core child)
        | _ -> visit_all (List.rev_append fields pending))
    | Term.VRigid (slot, [ Term.EProj _ ]) when corner && slot < first ->
        (* A projection of a datatype parameter is fixed before any path
           coordinate opens. *)
        visit_all pending
    | Term.VRigid (slot, Term.EApp argument :: projections)
      when Indices.field_access ~corner projections ->
        let argument = Eval.force_operand e.core argument in
        Indices.applied_field e ~corner ~first ~limit slot argument
        && visit_all pending
    | value ->
        (is_field constructor value
        || (not corner)
           && (not (has_indices constructor))
           && Faces.parameter_line e id ~first ~limit ~moving:false value)
        && visit_all pending
  and visit_all = function
    | [] -> true
    | child :: rest -> visit rest (Eval.force_operand e.core child)
  in
  visit [] value

let is_point constructor value =
  match Eval.force constructor.datatype.state.core value with
  | Term.VCon _ as point -> is_edge ~corner:false constructor point
  | _ -> false

let is_point_or_field constructor value =
  match Eval.force constructor.datatype.state.core value with
  | Term.VCon _ as point -> is_edge ~corner:false constructor point
  | value -> is_field constructor value

(* A path between [left] and [right] over the line [family]. *)
type path = { family : Term.value; left : Term.value; right : Term.value }

let path_view e type_ =
  Option.map
    (fun (_, family, left, right) -> { family; left; right })
    (Session.path_type e type_)

let both check { left; right; _ } = check left && check right

(* The family of [path] at the fresh coordinate [depth]. *)
let at_coordinate (e : Session.state) path depth =
  Eval.apply e.core path.family (Term.VRigid (depth, []))

(* Whether a value over the coordinate [depth] is the same at every point. *)
let is_constant (e : Session.state) depth value =
  not (Term.free_in 0 (Eval.quote e.core (depth + 1) value))

(* A relation parameter of the carrier can determine hidden vertices of an
   earlier line. Retry their equations before asking whether the square uses
   only rigid fields. *)
let solve_hidden_vertices constructor depth side =
  let { state = e; id; info; _ } = constructor.datatype in
  if
    depth = constructor.limit
    && depth > first_field constructor
    && info.parameters > 0
    && (not (has_indices constructor))
    && Term.postponed e.core <> []
  then
    match Eval.force e.core (at_coordinate e side (depth + 1)) with
    | Term.VDef (data, spine) when data = id ->
        check_parameters constructor (depth + 2) spine;
        Metas.retry_equations e
    | _ -> ()

let is_square constructor depth path side =
  let { state = e; id; _ } = constructor.datatype in
  depth = constructor.limit
  && Faces.constructor_square e id ~first:(first_field constructor) depth
       path.family path.left path.right side.left side.right
  && is_constant e depth side.family

let cube_target constructor depth path side =
  let { state = e; id; _ } = constructor.datatype in
  if
    depth = constructor.limit
    && depth = first_field constructor
    && not (has_indices constructor)
  then
    Faces.constructor_cube e id depth path.left path.right side.family side.left
      side.right
  else None

(* Examine a path's family at fresh points, not just at its endpoints, until
   it reaches the type that the constructor builds. Answers that type and the
   level after the coordinates that were opened. *)
let rec open_path constructor depth path =
  let e = constructor.datatype.state in
  let target = Eval.force e.core (at_coordinate e path depth) in
  match (Options.cubical e.options, target) with
  | `Erased, _ -> open_erased_path constructor depth path target
  | ( _,
      Term.VPi
        ( {
            Term.visibility = Term.Explicit;
            irrelevant = false;
            erased = false;
            flat = false;
            _;
          },
          _,
          body ) )
    when depth = constructor.limit && is_constant e depth target ->
      (* A line of functions, between functions that build points. *)
      let argument = Term.VRigid (depth + 1, []) in
      let builds_point fn =
        is_point constructor (Eval.apply e.core fn argument)
      in
      if not (both builds_point path) then refuse constructor;
      (depth + 2, Eval.instantiate e.core body argument)
  | _ -> (
      match path_view e target with
      | None ->
          if not (both (is_edge ~corner:false constructor) path) then
            refuse constructor;
          (depth + 1, target)
      | Some side ->
          solve_hidden_vertices constructor depth side;
          open_square constructor depth path target side)

(* In erased cubical mode allow direct lines and a square between two path
   fields with fixed endpoints. Constructor quantities still apply. *)
and open_erased_path constructor depth path target =
  let { state = e; id; _ } = constructor.datatype in
  let is_field = is_field constructor in
  if has_indices constructor then refuse constructor
  else
    match target with
    | Term.VDef (data, _)
      when data = id && both (is_point_or_field constructor) path ->
        (depth + 1, target)
    | _ -> (
        match path_view e target with
        | Some side
          when depth = constructor.limit && both is_field path
               && both is_field side && is_constant e depth target ->
            open_path constructor (depth + 1) side
        | _ -> refuse constructor)

(* [target], the family of [path], is itself the path type [side]. *)
and open_square constructor depth path target side =
  let { state = e; id; _ } = constructor.datatype in
  if is_square constructor depth path side then
    (depth + 2, at_coordinate e side (depth + 1))
  else
    match cube_target constructor depth path side with
    | Some target -> (depth + 3, target)
    | None ->
        if not (is_constant e depth target) then refuse constructor;
        let is_field = is_field constructor in
        let is_constant_face = Faces.constant_face e id (depth + 1) target in
        if
          (both is_field path && both is_field side)
          || (constructor.limit = 0 && both is_constant_face path)
        then open_path constructor (depth + 1) side
        else if
          depth = constructor.limit
          && both (is_edge ~corner:true constructor) side
        then (depth + 2, at_coordinate e side (depth + 1))
        else refuse constructor

(* A field bound before the first interval stays fixed, including under a
   parameter application. Keep the whole application for index unification.
   The parameter need not be injective. *)
let is_fixed_index constructor value =
  let e = constructor.datatype.state and first = first_field constructor in
  (* Projections do not introduce a coordinate. Each application must still
     use a bare field bound before the path. *)
  let is_fixed_elimination elimination =
    Term.tick e.core;
    match elimination with
    | Term.EProj _ -> true
    | Term.EApp field ->
        is_field constructor
          (Eval.force e.core (Eval.force_operand e.core field))
  in
  match value with
  | Term.VRigid (slot, (_ :: _ as spine)) when slot < first ->
      List.for_all is_fixed_elimination spine
  | value -> Faces.fixed_natural e ~first ~limit:constructor.limit value

let check_path_indices constructor spine =
  let { state = e; info; _ } = constructor.datatype in
  if has_indices constructor then
    let indices =
      Context.drop info.parameters (Session.arguments_of_spine e spine)
    in
    if
      List.compare_length_with indices info.indices <> 0
      || not (List.for_all (is_fixed_index constructor) indices)
    then refuse constructor

let check_path_target constructor path =
  let { state = e; id; _ } = constructor.datatype in
  let mode =
    match Options.cubical e.options with
    | `None -> refuse constructor
    | `Erased -> `Erased
    | `Full -> `Full
  in
  let level, target = open_path constructor constructor.limit path in
  match Eval.force e.core target with
  | Term.VDef (data, spine) when data = id ->
      check_path_indices constructor spine;
      Session.Ids.replace e.session.higher_inductive id mode;
      check_parameters constructor level spine
  | _ -> refuse constructor

(* Check that the constructor named by [token] builds its datatype, or a path
   in it, and count its fields. *)
let check datatype ~token ~origin type_ =
  let e = datatype.state in
  let rec check_result level type_ =
    let constructor = { datatype; token; origin; limit = level } in
    match Eval.force e.core type_ with
    | Term.VPi (_, _, closure) ->
        check_result (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VDef (target, spine) when target = datatype.id ->
        check_parameters constructor level spine;
        level
    | other -> (
        match path_view e other with
        | Some path ->
            check_path_target constructor path;
            level
        | None ->
            Session.fail e origin
              (Printf.sprintf "a constructor must build %s, not %s"
                 (Session.text e datatype.name)
                 (Session.render_term e
                    (Context.generic_names level)
                    (Eval.quote e.core level other))))
  in
  let first = datatype.parameters.level in
  check_result first type_ - first
