module BoxTransport = Eval_box_transport
module Fields = Eval_fields
module Function = Eval_function
module Glue = Eval_glue
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module PointTransport = Eval_point_transport
module TransportedPaths = Eval_transported_paths
module Build = Operands.Build

(* Count only the applications and lambdas on the head spine.
   Closing a dependent Pi binds its captures this way. At exact
   saturation the Pi binder is unchanged by all the substitutions. *)
let[@zero_alloc] rec function_binder remaining arguments body =
  if remaining = 0 then Null
  else
    match body with
    | Term.Pi (b, _, _)
      when arguments = 0 && b.Term.transport_levels <> Term.Unknown_levels ->
        This b
    | Term.App (fn, _) -> function_binder (remaining - 1) (arguments + 1) fn
    | Term.Lam (_, body) when arguments > 0 ->
        function_binder (remaining - 1) (arguments - 1) body
    | _ -> Null

(* The filler of a dependent pair transports along λ i → f (j ∧ i).
   With no argument yet, a function with known levels needs only its
   binder. Leave the original transport under the lambda so application
   still opens the domain and codomain in the current state. *)
let[@zero_alloc] delayed_binder st (names : Term.kan_names) family rest =
  match (rest, family) with
  | ( [],
      Term.VLam
        ( _,
          {
            body =
              Term.App
                ( Term.Var 3,
                  Term.App (Term.App (Term.Def op, Term.Var 1), Term.Var 0) );
            env = _ :: _ :: f :: _;
          } ) )
    when op >= 0 && op = names.endpoints.min && Eval_deferred.demand_enabled st
    -> (
      match Operands.peek_operand f with
      | This (Term.VLam (_, c)) -> function_binder 96 0 c.body
      | _ -> Null)
  | _ -> Null

(* A filler has exactly two live captures, f and the outer point j.
   Match the checked operation and the nonempty application separately.
   Other live binder terms would also change the fresh level. *)
let[@zero_alloc] filler_inputs st (names : Term.kan_names) family =
  let scope = st.Term.scope in
  match family with
  | Term.VLam
      ( {
          tactic = None;
          transport_levels = Term.Unknown_levels | Term.Closed_levels _;
          _;
        },
        {
          body =
            Term.App
              ( Term.Var 3,
                Term.App (Term.App (Term.Def op, Term.Var 1), Term.Var 0) );
          env = j :: _ :: cell :: _;
        } )
    when scope.opening_at >= 0
         && scope.opening_at < st.solved
         && op >= 0
         && op = names.Term.endpoints.min
         && (not scope.reading_line)
         && (not scope.reading_endpoint)
         && Eval_deferred.demand_enabled st -> (
      match (Operands.peek_operand j, Operands.peek_operand cell) with
      | This (Term.VRigid (point, [])), This (Term.VLam _ as source) ->
          #(This source, point)
      | _ -> #(Null, 0))
  | _ -> #(Null, 0)

(* [primTransp {ℓ} A φ a] reduces as upstream [primTransHComp] does, one
   type former at a time; decision 0607 records the rules. It is [a] where
   [φ] is [i1]. Otherwise the line [A] is opened at a fresh interval
   variable, and its type former decides:
   - a universe, a datatype without parameters or indices, a record without
     parameters or fields, and the builtin types with constant transport
     ([Level], [Char], [String], [Word64]) transport to [a];
   - a point constructor of a parameterized datatype transports to itself
     when transport is the identity at every field. A single direct
     parameter field can move along its own line. At fixed parameters, a
     recursive middle field can supply the filler for a final field. Two
     independent fields may follow direct parameters or an unchanged
     recursive application;
   - a function type, whose domain is the interval or a type known to be
     in a universe, transports an argument [u] backwards along the domain
     and the result forwards along the codomain.
   - Glue on the endpoint faces at extent zero transports through
     the source equivalence, the base line and the inverse target.
   - A composition in Set on the same faces traverses its three edges.
   Every other line keeps the application stuck. *)
let rec transport (engine : Operands.engine) st id (names : Term.kan_names)
    level family face base rest arguments =
  Limits.with_line_bounds st (fun () ->
      reduce_transport engine st id names level family face base rest arguments)

and reduce_transport (engine : Operands.engine) st id (names : Term.kan_names)
    level family face base rest arguments =
  Term.tick st;
  let face = engine.force st face in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one -> engine.apply_all st base rest
  | _ -> (
      let source = engine.force st family in
      let family =
        Fields.projected_family st (Fields.interior_family st source)
      in
      match delayed_binder st names family rest with
      | This b -> delay_function_transport id arguments b
      | Null ->
          if can_open_family st family then
            let #(capture, point) =
              match rest with
              | [] -> #(Null, 0)
              | _ :: _ -> filler_inputs st names family
            in
            match (capture, rest) with
            | This f, argument :: more -> (
                match Function.find_function st id names f point with
                | This entry ->
                    let result =
                      Function.resume_function engine st entry face base
                        argument
                    in
                    engine.apply_all st result more
                | Null ->
                    let prepare = This (f, point, st.solved, st.retractions) in
                    transport_open_line ~prepare engine st id names ~level
                      ~source ~family ~face ~base ~rest arguments)
            | _ ->
                transport_open_line engine st id names ~level ~source ~family
                  ~face ~base ~rest arguments
          else stuck_transport id arguments face family)

and can_open_family st family =
  (* A fully applied record can wait for a field projection. *)
  if
    st.Term.operand_capture = None
    && (not (Operands.rewriting_active st))
    && Fields.applied_record_family st family
  then false
  else
    match family with
    | Term.VLam _ -> true
    | Term.VDef (head, _) -> Interval.awaits_arguments st head
    | _ -> false

and stuck_transport id arguments face reason =
  Interval.interval_stuck id arguments [ face; reason ]

and transport_open_line ?(prepare = Null) (engine : Operands.engine) st id names
    ~level ~source ~family ~face ~base ~rest arguments =
  (* No live rigid variable of [family] is at [size] or above. Quotation at
     [size + 1] abstracts the fresh interval variable introduced here. *)
  let #(size, line) = engine.open_record_line st family in
  let line =
    TransportedPaths.project_transported_path engine st size face line
  in
  match (Function.transport_line engine st names size line, rest) with
  | `Base, _ -> engine.apply_all st base rest
  | `Glue (kit, la, lt, a, side, equiv), _
    when Interval.interval_endpoint st face = Some Term.Interval_zero ->
      Term.enter st;
      let result =
        Glue.transport_glue engine st id names size kit family la lt a side
          equiv base
      in
      st.depth <- st.depth - 1;
      engine.apply_all st result rest
  | `Universe (la, sides, a), _
    when Interval.interval_endpoint st face = Some Term.Interval_zero ->
      Term.enter st;
      let result =
        Glue.transport_universe engine st id names size la sides a base
      in
      st.depth <- st.depth - 1;
      engine.apply_all st result rest
  | (`Glue _ | `Universe _), _ -> stuck_transport id arguments face line
  | `Function (binder, _, _), [] -> delay_function_transport id arguments binder
  | `Function (binder, domain, codomain), argument :: rest ->
      let result =
        Function.transport_function ~prepare engine st id names size level
          binder.Term.transport_levels face base domain codomain argument
      in
      engine.apply_all st result rest
  | `Data (head, parameters), _ ->
      transport_data engine st id names size head parameters ~level ~source
        ~family ~face ~base ~rest arguments
  | `Stuck, [] -> (
      match try_uniform_glue engine st id names size line ~face ~base with
      | Some value -> value
      | None -> stuck_transport id arguments face line)
  | `Stuck, point :: rest when Interval.path_transport_ready st names ->
      transport_path_at engine st id names size line ~level ~face ~base point
        rest arguments
  | `Stuck, _ -> stuck_transport id arguments face line

(* Upstream's type-directed conversion applies a suspended transport to
   a fresh variable. Our untyped conversion needs that application in a
   lambda until the caller supplies the argument. *)
and delay_function_transport id arguments binder =
  let transport = Term.VDef (id, Term.spine_of arguments) in
  Term.VLam
    ( binder,
      {
        Term.env = [ { Term.operand_raw = transport } ];
        Term.body = Term.App (Term.Var 1, Term.Var 0);
      } )

and transport_data (engine : Operands.engine) st id names size head parameters
    ~level ~source ~family ~face ~base ~rest arguments =
  match engine.force st base with
  | Term.VCon (constructor, fields) as base -> (
      match
        PointTransport.transport_constructor engine st id names size face source
          head parameters constructor fields
      with
      | `Base -> engine.apply_all st base rest
      | `Moved value -> engine.apply_all st value rest
      | `Stuck reason -> stuck_transport id arguments face reason)
  | Term.VDef
      ( comp,
        [
          Term.EApp bottom;
          Term.EApp walls;
          Term.EApp extent;
          Term.EApp carrier;
          Term.EApp _;
        ] )
    when rest = []
         && BoxTransport.can_transport_box engine st names ~transport:id
              ~composition:comp ~face extent
         && BoxTransport.is_hit_box engine st head carrier extent ->
      BoxTransport.transport_box engine st id comp names level family face
        (Operands.force_operand st extent)
        (Operands.force_operand st walls)
        (Operands.force_operand st bottom)
  | Term.VDef
      (elim, [ Term.EApp i; Term.EApp path; Term.EApp y; Term.EApp x; _; _ ]) as
    value
    when rest = [] && elim >= 0 && elim = st.faces.path_elim
         && st.call_inference = Term.Unique
         && BoxTransport.can_transport st names ~transport:id
              ~composition:st.faces.hcomp -> (
      match
        BoxTransport.transport_edge engine st id names size head parameters
          ~level ~face ~i ~path ~x ~y
      with
      | This moved -> moved
      | Null -> stuck_transport id arguments face value)
  | other -> stuck_transport id arguments face other

(* Transport along a composition of types, or along a Glue type, whose own
   faces do not depend on the line. A caller that observes the result through
   [unglue], or needs it only to [eliminate] a composition, skips the
   uniform rules. *)
and try_uniform_glue ?(eliminate = false) ?(unglue = false) engine st id names
    size line ~face ~base =
  match line with
  | Term.VDef
      (head, [ Term.EApp a; Term.EApp sides; Term.EApp phi; Term.EApp ty; _ ])
    when (not unglue) && head >= 0 && head = st.Term.faces.hcomp
         && st.transp_proof && size > 0 && size < 4096
         && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && Interval.path_transport_ready st names ->
      uniform_universe_line engine st id names size ~a ~sides ~phi ~ty ~face
        ~base ~eliminate
  | Term.VDef
      ( head,
        [
          Term.EApp equiv;
          Term.EApp side;
          Term.EApp phi;
          Term.EApp a;
          Term.EApp lt;
          Term.EApp la;
        ] )
    when head >= 0 && not eliminate ->
      uniform_glue_line engine st id names size head ~equiv ~side ~phi ~a ~lt
        ~la ~face ~base ~unglue
  | _ -> None

and uniform_universe_line (engine : Operands.engine) st id names size ~a ~sides
    ~phi ~ty ~face ~base ~eliminate =
  match engine.force st (Operands.force_operand st ty) with
  | Term.VSort (Term.VUniverse la) ->
      Term.enter st;
      let phi = Operands.force_operand st phi
      and sides = Operands.force_operand st sides
      and a = Operands.force_operand st a in
      let uniform =
        if
          (not eliminate)
          && Interval.interval_endpoint st face = Some Term.Interval_zero
        then Glue.uniform_universe engine st id names size la phi sides a base
        else None
      in
      let result =
        match uniform with
        | Some _ -> uniform
        | None ->
            Eval_fibres.transport ~system:Universe engine st id names size la
              phi sides a face base ~eliminate
      in
      st.Term.depth <- st.Term.depth - 1;
      result
  | _ -> None

and uniform_glue_line engine st id names size head ~equiv ~side ~phi ~a ~lt ~la
    ~face ~base ~unglue =
  let equiv = Operands.force_operand st equiv in
  let side = Operands.force_operand st side in
  let phi = Operands.force_operand st phi in
  let a = Operands.force_operand st a in
  let lt = Operands.force_operand st lt in
  let la = Operands.force_operand st la in
  match st.Term.globals.(head).definition with
  | Term.Primitive (Term.Kan (Term.Glue_type kit, other))
    when other = names && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && Interval.path_transport_ready st names ->
      Term.enter st;
      let uniform =
        if unglue then None
        else
          Glue.transport_uniform_glue engine st names size kit la lt a phi side
            equiv face base
      in
      let result =
        match uniform with
        | Some _ -> uniform
        | None ->
            Eval_fibres.transport engine st id names size la phi side a face
              base
              ~system:(Glue (kit, lt, equiv))
              ~eliminate:unglue
      in
      st.depth <- st.depth - 1;
      result
  | _ -> None

and transport_path_at engine st id names size line ~level ~face ~base point rest
    arguments =
  match line with
  | Term.VDef (p, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp _ ])
    when p = st.Term.faces.path ->
      let y = Operands.force_operand st y in
      let x = Operands.force_operand st x in
      let family = Operands.force_operand st family in
      TransportedPaths.transport_path engine st id names size level family x y
        face base point rest
  | _ -> stuck_transport id arguments face line
