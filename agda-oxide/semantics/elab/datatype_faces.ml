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
let rec fixed_natural e ~first ~limit value =
  Term.tick e.Session.core;
  match Eval.force e.core value with
  | Term.VRigid (i, []) -> first <= i && i < limit
  | Term.VCon (c, [ n ]) when c = e.core.nat_suc ->
      let n = Eval.force_operand e.Session.core n in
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

(* A point [c : A → D] can carry a loop [f x] in an earlier closed
   datatype A. Match the whole application, including its two endpoints.
   Both outer edges must compute to [c x] at a fresh coordinate. *)
let point_loop_square e data slot family left right x y =
  let core = e.Session.core in
  let force arg = Eval.force core (Eval.force_operand core arg) in
  let field arg =
    match force arg with Term.VRigid (i, []) -> i = slot - 1 | _ -> false
  in
  let coordinate arg =
    match force arg with
    | Term.VRigid (j, []) -> j = slot
    | point -> (
        match Eval.interval_view core point with
        | Eval.Interval_complement (Term.VRigid (j, [])) -> j = slot
        | _ -> false)
  in
  let applied_loop path =
    match force path with
    | Term.VBlocked (fn, [ Term.EApp arg ], blocker)
      when blocker = Term.rigid && fn < data && field arg -> (
        let entry = Term.global core fn in
        (not entry.sealed)
        &&
        match entry.definition with
        | Term.Function { tree = Some _; builtin = None; _ } -> true
        | _ -> false)
    | _ -> false
  in
  let closed_carrier line =
    let fresh = Term.VRigid (slot + 1, []) in
    match Eval.force core (Eval.apply core (force line) fresh) with
    | Term.VDef (carrier, []) when carrier >= 0 && carrier < data -> (
        match Session.datatype_of e carrier with
        | Some ty ->
            ty.defined && ty.parameters = 0 && ty.indices = 0 && not ty.record
        | None -> false)
    | _ -> false
  in
  let loop arg =
    match force arg with
    | Term.VDef
        ( op,
          [
            Term.EApp i;
            Term.EApp path;
            Term.EApp b;
            Term.EApp a;
            Term.EApp line;
            Term.EApp _;
          ] )
      when op = core.faces.path_elim ->
        field a && field b && coordinate i && applied_loop path
        && closed_carrier line
    | _ -> false
  in
  match (Eval.force core x, Eval.force core y) with
  | Term.VCon (c, [ a ]), Term.VCon (d, [ b ]) when c = d ->
      let info = Session.constructor_of e c in
      let fixed v =
        match Eval.force core v with
        | Term.VCon (p, [ arg ]) -> p = c && field arg
        | _ -> false
      in
      let boundary endpoint edge =
        endpoint >= 0
        &&
        match
          Session.path_type e
            (Eval.apply core family (Term.VDef (endpoint, [])))
        with
        | Some (level, family, a, b) ->
            fixed a && fixed b
            && fixed
                 (Eval.apply_global core core.faces.path_elim
                    [ level; family; a; b; edge; Term.VRigid (slot, []) ])
        | _ -> false
      in
      info.datatype = data && info.fields = 1
      && ((field a && loop b) || (field b && loop a))
      && boundary core.faces.endpoints.zero left
      && boundary core.faces.endpoints.one right
  | _ -> false

(* Positivity inspects the two outer boundaries. Inside the family
   only a point or an earlier line applied to rigid fields may occur.
   The signature checker has already compared the four corners. *)
let constructor_square e data ~first slot family left right x y =
  let earlier constructor args =
    let info = Session.constructor_of e constructor in
    info.Term.datatype = data && List.compare_length_with args info.fields = 0
  in
  let boundary name value =
    match Eval.force e.Session.core value with
    | Term.VCon (id, args) -> (slot <> 0 || args = []) && earlier id args
    | Term.VLam (_, body) when first > 0 ->
        parameter_line e data ~first ~limit:slot ~moving:true
          (Eval.instantiate e.core body (Term.VRigid (slot, [])))
    | _ when slot <> 0 -> false
    | _ -> (
        match Session.builtin e name with
        | Some side ->
            constant_face e data slot
              (Eval.apply e.core family (Term.VDef (side, [])))
              value
        | None -> false)
  in
  let point value =
    match Eval.force e.core value with
    | Term.VCon (id, args) ->
        earlier id args && Indices.square_fields e ~first ~limit:slot args
    | _ -> false
  in
  (* A point may wrap a single earlier line, as in [up (unit xs i)].
     Its siblings and the opposite point remain fixed. Admit at most
     one further layer of saturated points with fixed arguments. *)
  let wrapped value =
    let fixed arg =
      Term.tick e.core;
      match Eval.force e.core arg with
      | Term.VRigid (i, ([] | [ Term.EProj _ ])) when i < first -> true
      | arg -> fixed_natural e ~first ~limit:slot arg
    in
    let rec fields moving = function
      | [] -> Some moving
      | arg :: rest -> (
          let arg = Eval.force_operand e.Session.core arg in
          Term.tick e.core;
          match Eval.force e.core arg with
          | Term.VCon (id, args) when earlier id args ->
              if Eval.for_all_values e.Session.core fixed args then
                fields moving rest
              else None
          | arg when fixed arg -> fields moving rest
          | arg
            when (not moving) && Indices.line_side e data ~first ~limit:slot arg
            ->
              fields true rest
          | _ -> None)
    in
    match Eval.force e.core value with
    | Term.VCon (id, args) when earlier id args -> fields false args
    | _ -> None
  in
  let x_line = Indices.line_side e data ~first ~limit:slot x
  and y_line = Indices.line_side e data ~first ~limit:slot y in
  (((slot = 0 || x_line || y_line) && (x_line || point x) && (y_line || point y))
  || parameter_line e data ~first ~limit:slot ~moving:true x
     && parameter_line e data ~first ~limit:slot ~moving:true y
  || slot > first
     &&
     match (wrapped x, wrapped y) with
     | Some true, Some false | Some false, Some true -> true
     | _ -> false)
  && boundary "IZERO" left && boundary "IONE" right
  || first = 0 && slot = 1
     && (Term.datatype_info e.core data).indices = 0
     && e.core.operand_capture = None
     && (not (Eval.rewriting_active e.core))
     && point_loop_square e data slot family left right x y

(* A cube without constructor fields may join two earlier squares.
   At a fresh coordinate, its middle edges are earlier constructors
   or earlier squares applied at that coordinate. Only fixed parameters
   may occur in the faces hidden inside the path family. *)
let constructor_cube e data slot left right edge x y =
  let fixed value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VRigid (i, ([] | [ Term.EProj _ ])) -> i < slot
    | _ -> false
  in
  let earlier id args =
    let info = Session.constructor_of e id in
    info.Term.datatype = data
    && List.compare_length_with args info.fields = 0
    && Eval.for_all_values e.Session.core fixed args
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
