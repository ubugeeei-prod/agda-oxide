(* Test a path defined by interval clauses (such as refl) or by
   lambdas at fresh interior coordinates until we reach a point. *)
let rec constant_face e data slot type_ value =
  Term.tick e.Session.core;
  match Session.path_type e type_ with
  | None -> (
      match Eval.force e.core value with
      | Term.VCon (id, []) ->
          let info = Session.constructor_of e id in
          info.Term.datatype = data && info.fields = 0
      | _ -> false)
  | Some (level, family, x, y) -> (
      let point = Term.VRigid (slot, []) in
      match Session.builtin e "PATHAPPLY" with
      | None -> false
      | Some apply ->
          let value =
            Eval.apply_global e.core apply [ level; family; x; y; value; point ]
          in
          constant_face e data (slot + 1) (Eval.apply e.core family point) value
      )

(* A successor prefix preserves the dependency of its tail. Require
   the tail itself to be a field bound before the first interval. *)
let rec fixed_natural (e : Session.state) ~first ~limit value =
  Term.tick e.core;
  match Eval.force e.core value with
  | Term.VRigid (i, []) -> first <= i && i < limit
  | Term.VCon (c, [ n ]) when c = e.core.nat_suc ->
      let n = Eval.force_operand e.core n in
      fixed_natural e ~first ~limit n
  | _ -> false

(* An earlier line may be evaluated at an interval parameter before
   another path opens. Inside a square its coordinate can also combine
   those parameters and the one fresh interval. Keep both the interval
   expressions and the constructor nesting bounded. *)
let parameter_line e data ~first ~limit ~moving value =
  let rec coordinate fuel value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VRigid (slot, []) -> slot < first || (moving && slot = limit)
    | value when moving && fuel > 0 -> (
        match Eval.interval_view e.core value with
        | Eval.Interval_join (a, b) | Eval.Interval_meet (a, b) ->
            coordinate (fuel - 1) a && coordinate (fuel - 1) b
        | _ -> false)
    | _ -> false
  in
  let earlier c args =
    let info = Session.constructor_of e c in
    info.Term.datatype = data && List.compare_length_with args info.fields = 0
  in
  let rec line nested value =
    match Eval.path_constructor e.core value with
    | Some (c, _ :: args, Eval.Line_faces (i, _, _)) ->
        earlier c args && coordinate 2 i
        && Eval.for_all_values e.core (argument nested) args
    | _ -> false
  and argument nested value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VRigid (slot, []) -> first <= slot && slot < limit
    | Term.VCon (c, args) when nested ->
        earlier c args && Indices.square_fields e ~first ~limit args
    | value -> nested && moving && line false value
  in
  first > 0 && line true (Eval.force e.core value)

(* Whether the value is the variable [slot], or its complement. *)
let is_coordinate core slot value =
  match value with
  | Term.VRigid (other, []) -> other = slot
  | point -> (
      match Eval.interval_view core point with
      | Eval.Interval_complement (Term.VRigid (other, [])) -> other = slot
      | _ -> false)

(* Whether the path is an application [f x] of an earlier definition to the
   field [x], the variable [field]. *)
let is_applied_loop core data ~field path =
  match path with
  | Term.VBlocked (fn, [ Term.EApp argument ], blocker)
    when blocker = Term.rigid && fn < data -> (
      match Eval.force core (Eval.force_operand core argument) with
      | Term.VRigid (slot, []) when slot = field -> (
          match Term.global core fn with
          | {
           sealed = false;
           definition = Term.Function { tree = Some _; builtin = None; _ };
           _;
          } ->
              true
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Whether the type is an earlier datatype without parameters or indices. *)
let is_closed_datatype e data type_ =
  match type_ with
  | Term.VDef (carrier, []) when carrier >= 0 && carrier < data -> (
      match Session.datatype_of e carrier with
      | Some info ->
          info.Term.defined && info.parameters = 0 && info.indices = 0
          && not info.record
      | None -> false)
  | _ -> false

(* A point [c : A → D] can carry a loop [f x] in an earlier closed
   datatype A. Match the whole application, including its two endpoints.
   Both outer edges must compute to [c x] at a fresh coordinate. *)
let point_loop_square e data slot family left right x y =
  let core = e.Session.core in
  let field = slot - 1 in
  let force argument = Eval.force core (Eval.force_operand core argument) in
  let is_field argument =
    match force argument with
    | Term.VRigid (other, []) -> other = field
    | _ -> false
  in
  let is_loop argument =
    match force argument with
    | Term.VDef
        ( operation,
          [
            Term.EApp point;
            Term.EApp path;
            Term.EApp finish;
            Term.EApp start;
            Term.EApp line;
            Term.EApp _;
          ] )
      when operation = core.faces.path_elim ->
        is_field start && is_field finish
        && is_coordinate core slot (force point)
        && is_applied_loop core data ~field (force path)
        &&
        let fresh = Term.VRigid (slot + 1, []) in
        is_closed_datatype e data
          (Eval.force core (Eval.apply core (force line) fresh))
    | _ -> false
  in
  match (Eval.force core x, Eval.force core y) with
  | Term.VCon (constructor, [ a ]), Term.VCon (other, [ b ])
    when constructor = other ->
      let is_point value =
        match Eval.force core value with
        | Term.VCon (id, [ argument ]) -> id = constructor && is_field argument
        | _ -> false
      in
      let is_constant_edge endpoint edge =
        endpoint >= 0
        &&
        match
          Session.path_type e
            (Eval.apply core family (Term.VDef (endpoint, [])))
        with
        | Some (level, family, a, b) ->
            is_point a && is_point b
            && is_point
                 (Eval.apply_global core core.faces.path_elim
                    [ level; family; a; b; edge; Term.VRigid (slot, []) ])
        | _ -> false
      in
      let info = Session.constructor_of e constructor in
      info.datatype = data && info.fields = 1
      && ((is_field a && is_loop b) || (is_field b && is_loop a))
      && is_constant_edge core.faces.endpoints.zero left
      && is_constant_edge core.faces.endpoints.one right
  | _ -> false

(* Whether an earlier constructor of the datatype is saturated. *)
let is_saturated_point e data constructor arguments =
  let info = Session.constructor_of e constructor in
  info.Term.datatype = data
  && List.compare_length_with arguments info.fields = 0

(* A point may wrap a single earlier line, as in [up (unit xs i)].
   Its siblings and the opposite point remain fixed. Admit at most
   one further layer of saturated points with fixed arguments. Answers whether
   the point [value] wraps a line, or [None] for any other value. *)
let wraps_line (e : Session.state) data ~first ~limit value =
  let is_fixed argument =
    Term.tick e.core;
    match Eval.force e.core argument with
    | Term.VRigid (slot, ([] | [ Term.EProj _ ])) when slot < first -> true
    | argument -> fixed_natural e ~first ~limit argument
  in
  let rec scan has_line = function
    | [] -> Some has_line
    | argument :: rest -> (
        let argument = Eval.force_operand e.core argument in
        Term.tick e.core;
        match Eval.force e.core argument with
        | Term.VCon (id, fields) when is_saturated_point e data id fields ->
            if Eval.for_all_values e.core is_fixed fields then
              scan has_line rest
            else None
        | argument when is_fixed argument -> scan has_line rest
        | argument
          when (not has_line) && Indices.line_side e data ~first ~limit argument
          ->
            scan true rest
        | _ -> None)
  in
  match Eval.force e.core value with
  | Term.VCon (id, fields) when is_saturated_point e data id fields ->
      scan false fields
  | _ -> None

(* Positivity inspects the two outer boundaries. Inside the family
   only a point or an earlier line applied to rigid fields may occur.
   The signature checker has already compared the four corners. *)
let constructor_square (e : Session.state) data ~first slot family left right x
    y =
  let limit = slot in
  let is_boundary endpoint value =
    match Eval.force e.core value with
    | Term.VCon (id, arguments) ->
        (slot <> 0 || arguments = []) && is_saturated_point e data id arguments
    | Term.VLam (_, body) when first > 0 ->
        parameter_line e data ~first ~limit ~moving:true
          (Eval.instantiate e.core body (Term.VRigid (slot, [])))
    | _ when slot <> 0 -> false
    | _ -> (
        match Session.builtin e endpoint with
        | Some side ->
            constant_face e data slot
              (Eval.apply e.core family (Term.VDef (side, [])))
              value
        | None -> false)
  in
  let is_point value =
    match Eval.force e.core value with
    | Term.VCon (id, arguments) ->
        is_saturated_point e data id arguments
        && Indices.square_fields e ~first ~limit arguments
    | _ -> false
  in
  let is_line = Indices.line_side e data ~first ~limit in
  let x_line = is_line x and y_line = is_line y in
  let joins_line () =
    (slot = 0 || x_line || y_line)
    && (x_line || is_point x)
    && (y_line || is_point y)
  in
  let joins_parameter_lines () =
    parameter_line e data ~first ~limit ~moving:true x
    && parameter_line e data ~first ~limit ~moving:true y
  in
  let joins_wrapped_line () =
    slot > first
    &&
    let x_wraps = wraps_line e data ~first ~limit x in
    let y_wraps = wraps_line e data ~first ~limit y in
    match (x_wraps, y_wraps) with
    | Some x_wraps, Some y_wraps -> x_wraps <> y_wraps
    | _ -> false
  in
  (joins_line () || joins_parameter_lines () || joins_wrapped_line ())
  && is_boundary "IZERO" left && is_boundary "IONE" right
  || first = 0 && slot = 1
     && (Term.datatype_info e.core data).indices = 0
     && e.core.operand_capture = None
     && (not (Eval.rewriting_active e.core))
     && point_loop_square e data slot family left right x y

(* A cube without constructor fields may join two earlier squares.
   At a fresh coordinate, its middle edges are earlier constructors
   or earlier squares applied at that coordinate. Only fixed parameters
   may occur in the faces hidden inside the path family. *)
let constructor_cube (e : Session.state) data slot left right edge x y =
  let fixed value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VRigid (i, ([] | [ Term.EProj _ ])) -> i < slot
    | _ -> false
  in
  let earlier id args =
    let info = Session.constructor_of e id in
    info.Term.datatype = data
    && List.compare_length_with args info.fields = 0
    && Eval.for_all_values e.core fixed args
  in
  let face value =
    match Eval.force e.core value with
    | Term.VCon (id, args) -> earlier id args
    | _ -> false
  in
  let side value =
    (* [path_constructor] takes the interval argument from the value it
       observed. *)
    match Eval.path_constructor e.core (Eval.force e.core value) with
    | Some
        ( id,
          { Term.operand_raw = Term.VRigid (i, []) } :: args,
          Eval.Line_faces _ ) ->
        i = slot && earlier id args
    | _ -> face value
  in
  if face left && face right && side x && side y then
    match
      Session.path_type e (Eval.apply e.core edge (Term.VRigid (slot + 1, [])))
    with
    | Some (_, family, a, b) when face a && face b -> (
        let carrier = Eval.apply e.core family (Term.VRigid (slot + 2, [])) in
        match Eval.force e.core carrier with
        | Term.VDef (id, _) when id = data -> Some carrier
        | _ -> None)
    | _ -> None
  else None
