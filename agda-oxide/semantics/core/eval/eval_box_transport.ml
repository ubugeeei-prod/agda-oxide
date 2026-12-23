module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Operands = Eval_operands
module Paths = Eval_paths
module Readback = Eval_readback
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* Whether transport can cross a composition of its own Kan operations. *)
let can_transport st names ~transport ~composition =
  composition >= 0
  && composition = st.Term.faces.hcomp
  && transport = st.faces.transport
  && st.operand_capture = None
  && (not (Operands.rewriting_active st))
  && Interval.path_transport_ready st names
  && (not (Term.global st composition).sealed)
  && not (Term.global st transport).sealed

let can_transport_box engine st names ~transport ~composition ~face extent =
  can_transport st names ~transport ~composition
  && (Interval.interval_endpoint st face = Some Term.Interval_zero
     ||
     let covered slot =
       Function.endpoint_faces engine st slot (Operands.force_operand st extent)
     in
     match face with
     | Term.VRigid (i, []) -> covered i
     | _ -> (
         match Interval.interval_view st face with
         | Interval_complement (Term.VRigid (i, [])) -> covered i
         | _ -> false))

(* The variable that an extent mentions first, within a bounded prefix. *)
let rec coordinate (engine : Operands.engine) st fuel v =
  if fuel = 0 then -1
  else (
    Term.tick st;
    match engine.force st v with
    | Term.VRigid (i, []) -> i
    | value -> (
        match Interval.interval_view st value with
        | Interval.Interval_complement (Term.VRigid (i, [])) -> i
        | Interval.Interval_join (x, _) | Interval.Interval_meet (x, _) ->
            coordinate engine st (fuel - 1) x
        | _ -> -1))

(* Comparing mapped walls over several coordinates still requires
   restricting their systems on each face. Admit one coordinate. *)
let single_coordinate (engine : Operands.engine) st extent =
  match engine.force st extent with
  | Term.VRigid (_, []) -> true
  | value -> (
      match Interval.interval_view st value with
      | Interval.Interval_complement (Term.VRigid (_, [])) -> true
      | _ ->
          let i = coordinate engine st 32 value in
          i >= 0 && Function.endpoint_faces engine st i value)

(* Whether the type takes [n] arguments and returns a path. *)
let rec returns_path st n = function
  | Term.Pi (_, _, body) when n > 0 ->
      Term.tick st;
      returns_path st (n - 1) body
  | result -> (
      match Term.spine4 result with
      | Term.Applied4 (Term.Def p, _, _, _, _) ->
          n = 0 && p = st.Term.faces.path
      | _ -> false)

(* Agda's compData distributes transport over a homogeneous composition
   of a higher inductive type. Require a visible path constructor and
   bound both the constructor scan and the telescope of each candidate. *)
let is_hit_box (engine : Operands.engine) st data carrier extent =
  let info = Term.datatype_info st data in
  match engine.force st (Operands.force_operand st carrier) with
  | Term.VDef (head, params)
    when head = data
         && (not (Term.global st data).sealed)
         && info.defined && (not info.record) && info.indices = 0
         && info.parameters > 0 && info.parameters <= 32
         && Array.length info.constructors <= 32
         && List.compare_length_with params info.parameters = 0
         && single_coordinate engine st (Operands.force_operand st extent)
         && List.for_all (function Term.EApp _ -> true | _ -> false) params ->
      Array.exists
        (fun edge ->
          Term.tick st;
          let con = Term.constructor_info st edge in
          let n = con.parameters + con.fields in
          n <= 64
          && (not (Term.global st edge).sealed)
          && returns_path st n (Term.global st edge).type_)
        info.constructors
  | _ -> false

(* Agda's [compData] transports a box by mapping the same transport
   over its walls and base. Preserve the original composition extent. *)
let transport_box (engine : Operands.engine) st id comp (names : Term.kan_names)
    level family face extent walls bottom =
  let b = Build.create () in
  let cap = Build.capture b in
  let move =
    Build.applied (Build.global id) [ cap level; cap family; cap face ]
  in
  let u = cap walls in
  let system =
    Build.lambda "j"
      (fun j ->
        Build.lambda ~irrelevant:true "o" (fun o -> move <@> (u <@> j <@> o)))
      0
  in
  let one = Term.VDef (names.Term.endpoints.one, []) in
  Term.enter st;
  let start = engine.apply_global st id [ level; family; face; bottom ] in
  let result =
    engine.apply_global st comp
      [
        engine.apply st level one;
        engine.apply st family one;
        extent;
        engine.eval st (Build.environment b) system;
        start;
      ]
  in
  st.depth <- st.depth - 1;
  result

(* The level and type at the end of the parameters [arguments] of a datatype
   of type [type_]. *)
let rec payload (engine : Operands.engine) st type_ arguments =
  match (engine.force st type_, arguments) with
  | Term.VPi (_, _, body), a :: (_ :: _ as rest) ->
      payload engine st (engine.instantiate st body a) rest
  | Term.VPi (_, Term.VSort (Term.VUniverse level), _), [ a ] -> Some (level, a)
  | _ -> None

(* Whether [face] is empty or an endpoint of [i] already covers it. *)
let covered_edge st face i =
  match (i, face) with
  | Term.VRigid (_, []), _ ->
      Interval.interval_endpoint st face = Some Term.Interval_zero
  | _, Term.VRigid (a, []) -> (
      match Interval.interval_view st i with
      | Interval.Interval_complement (Term.VRigid (b, [])) -> a = b
      | _ -> false)
  | _ -> false

(* The edge that [constructor] draws from [x] to [y] at [arg] moved along the
   constant line at type [a], closed by walls that stay at the two points. *)
let move_edge (engine : Operands.engine) st id (names : Term.kan_names) data
    ~level ~face ~i ~x ~y constructor arg payload_level a =
  let force op = engine.force st (Operands.force_operand st op) in
  let const = Fields.constant_line in
  let moved =
    engine.apply_global st id
      [ const payload_level; const a; face; Operands.force_operand st arg ]
  in
  let edge = Term.VCon (constructor, [ { Term.operand_raw = moved } ]) in
  let level = engine.apply st level (Term.VDef (names.endpoints.one, [])) in
  let x = force x and y = force y in
  let bottom =
    engine.apply_global st st.Term.faces.path_elim
      [ level; const data; x; y; edge; i ]
  in
  let neg = engine.apply_global st names.negation [ i ] in
  let extent = engine.apply_global st names.endpoints.max [ neg; i ] in
  let side v =
    Term.VLam
      ( { (Term.explicit "o") with irrelevant = true },
        { Term.body = Term.Var 1; env = [ { Term.operand_raw = v } ] } )
  in
  let walls =
    engine.apply_global st st.faces.union
      [ level; neg; i; side data; side x; side y ]
  in
  engine.apply_global st st.faces.hcomp
    [ level; data; extent; const walls; bottom ]

(* The boundary clause generated by Agda's defineKanOperationD for an
   interval constructor has two fixed walls when both endpoints are
   nullary points. Keep the old edge on the transport face by requiring
   that face to be empty or already covered by an endpoint. The result is [Null] when
   the constructor or face has another form. *)
let transport_edge (engine : Operands.engine) st id names size head parameters
    ~level ~face ~i ~path ~x ~y =
  let force op = engine.force st (Operands.force_operand st op) in
  let data = Term.VDef (head, parameters) in
  match (force path, force i) with
  | Term.VCon (constructor, [ arg ]), i
    when covered_edge st face i
         && Paths.suspension_edge st head = This constructor
         && not (Readback.mentions_parent engine st size data) -> (
      match
        payload engine st (Term.global st head).type_value
          (Operands.arguments_of st parameters)
      with
      | None -> Null
      | Some (payload_level, a) ->
          Term.enter st;
          let result =
            move_edge engine st id names data ~level ~face ~i ~x ~y constructor
              arg payload_level a
          in
          st.depth <- st.depth - 1;
          This result)
  | _ -> Null
