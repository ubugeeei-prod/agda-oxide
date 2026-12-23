(* Eliminators of glued types: read the base of a glued element. *)

module Fibres = Eval_fibres
module Interval = Eval_interval
module Lines = Eval_lines
module Operands = Eval_operands
module Transport = Eval_transport

(* Where the face holds, a glued type is its side and so are its elements. *)
let on_side (engine : Operands.engine) st id face side rest arguments =
  let face = engine.force st face in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one ->
      engine.apply_all st
        (engine.apply st side (Term.VDef (Term.erased, [])))
        rest
  | _ -> Interval.interval_stuck id arguments [ face ]

let plain_evaluation st =
  st.Term.operand_capture = None && not (Operands.rewriting_active st)

(* An element transported along a line of glued types. *)
let transported ?unglue ?eliminate (engine : Operands.engine) st id names head
    ~face ~element ~base ~line_face ~family rest arguments =
  let family = engine.force st (Operands.force_operand st family) in
  let #(size, line) = engine.open_record_line st family in
  match
    Transport.try_uniform_glue ?unglue ?eliminate engine st head names size line
      ~face:(Operands.force_operand st line_face)
      ~base:(Operands.force_operand st base)
  with
  | Some value -> engine.apply_all st value rest
  | None -> Interval.interval_stuck id arguments [ face; element ]

(* [unglue] applies the equivalence where the face holds. Elsewhere it
   reads the base of a constructor, a composition or a transport. *)
let unglue (engine : Operands.engine) st id names ~equiv_fun ~glue ~la ~lt ~base
    ~face ~family ~equiv ~element rest arguments =
  let face = engine.force st face in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one ->
      engine.apply_all st
        (Interval.glue_image engine st equiv_fun la lt base family equiv element)
        rest
  | _ -> (
      match engine.force st element with
      | Term.VDef (head, [ Term.EApp base; _; _; _; _; _; _; _ ])
        when head = glue ->
          let base = Operands.force_operand st base in
          engine.apply_all st base rest
      | Term.VDef
          (h, [ Term.EApp x; Term.EApp u; Term.EApp psi; Term.EApp ty; _ ])
        when h = st.Term.faces.hcomp && h >= 0 && plain_evaluation st
             && Interval.path_transport_ready st names
             && Lines.glue_domain st
                  (engine.force st (Operands.force_operand st ty)) ->
          let force x = Operands.force_operand st x in
          let result =
            Fibres.unglue_box engine st id names
              (Equivalence (equiv_fun, lt, equiv))
              la face family base (force psi) (force u) (force x)
          in
          engine.apply_all st result rest
      | Term.VDef
          (head, [ Term.EApp base; Term.EApp line_face; Term.EApp family; _ ])
        as element
        when head = st.faces.transport && st.operand_capture = None
             && (match st.universe_kit with
                | Some { extension = Some ext; _ } -> id = ext.unglue
                | _ -> false)
             && not (Operands.rewriting_active st) ->
          transported ~unglue:true engine st id names head ~face ~element ~base
            ~line_face ~family rest arguments
      | element -> Interval.interval_stuck id arguments [ face; element ])

(* The type a composition in a universe is built from. *)
let composed_carrier (engine : Operands.engine) st hcomp type_ =
  match engine.force st type_ with
  | Term.VDef (head, [ Term.EApp carrier; _; _; Term.EApp sort; _ ])
    when head = hcomp
         &&
         match engine.force st (Operands.force_operand st sort) with
         | Term.VSort (Term.VUniverse _) -> true
         | _ -> false ->
      This carrier
  | _ -> Null

(* In a composition of types the sides are glued along the transport of a
   line, read backwards from its final end. *)
let unglue_universe (engine : Operands.engine) st id names ~transport ~glue
    ~level ~face ~family ~sub ~element rest arguments =
  let face = engine.force st face in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one ->
      engine.apply_all st
        (Interval.transport_back engine st names transport level family element)
        rest
  | _ -> (
      match engine.force st element with
      | Term.VDef (head, [ Term.EApp base; _; _; _; _; _ ]) when head = glue ->
          let base = Operands.force_operand st base in
          engine.apply_all st base rest
      | Term.VDef
          (h, [ Term.EApp x; Term.EApp u; Term.EApp psi; Term.EApp ty; _ ]) as
        element
        when h = st.Term.faces.hcomp && h >= 0 && st.faces.union >= 0
             && st.universe_kit <> None && plain_evaluation st
             && Interval.path_transport_ready st names -> (
          let force x = Operands.force_operand st x in
          match composed_carrier engine st h (force ty) with
          | This carrier ->
              let result =
                Fibres.unglue_box engine st id names
                  (Reversed (transport, sub))
                  level face family (force carrier) (force psi) (force u)
                  (force x)
              in
              engine.apply_all st result rest
          | Null -> Interval.interval_stuck id arguments [ face; element ])
      | Term.VDef
          (head, [ Term.EApp base; Term.EApp line_face; Term.EApp family; _ ])
        as element
        when head = transport && st.universe_kit <> None && plain_evaluation st
        ->
          transported ~eliminate:true engine st id names transport ~face
            ~element ~base ~line_face ~family rest arguments
      | element -> Interval.interval_stuck id arguments [ face; element ])
