module Faces = Eval_faces
module Fields = Eval_fields
module Function = Eval_function
module Glue = Eval_glue
module Interval = Eval_interval
module Limits = Eval_limits
module Lines = Eval_lines
module Operands = Eval_operands
module Paths = Eval_paths
module PointTransport = Eval_point_transport
module Readback = Eval_readback
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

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
  let line = project_transported_path engine st size face line in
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

(* A path projection can expose a composition of universes. Demand the
   transported point only when it supplies the type line. Ordinary
   projections keep the path's endpoints for conversion. *)
and project_transported_path (engine : Operands.engine) st size face line =
  match line with
  | Term.VDef
      ( elim,
        [
          Term.EProj (field, projection);
          Term.EApp point;
          Term.EApp path;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
        ] )
    when elim >= 0
         && elim = st.Term.faces.path_elim
         && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && Interval.interval_endpoint st face = Some Term.Interval_zero
         && is_transported_path engine st path ->
      let point = Operands.force_operand st point in
      let path = Operands.force_operand st path in
      Term.enter st;
      let projected =
        engine.project st (engine.apply st path point) field projection
      in
      st.depth <- st.depth - 1;
      projected
  | Term.VDef
      ( elim,
        [
          Term.EApp point;
          Term.EApp path;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
        ] )
    when elim >= 0
         && elim = st.Term.faces.path_elim
         && st.transp_proof && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && Interval.interval_endpoint st face = Some Term.Interval_zero -> (
      let point = Operands.force_operand st point in
      let path = Operands.force_operand st path in
      match (point, path) with
      | Term.VRigid (i, []), Term.VDef (head, spine)
        when i = size && head >= 0 && Paths.path_composition st head spine ->
          Term.enter st;
          let composed = engine.apply st path point in
          st.depth <- st.depth - 1;
          composed
      | _ -> line)
  | _ -> line

and is_transported_path engine st path =
  match Operands.force_operand st path with
  | Term.VDef (head, spine) ->
      head >= 0 && Interval.path_transport engine st head spine
  | _ -> false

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
         && can_transport_box engine st names ~transport:id ~composition:comp
              ~face extent
         && is_hit_box engine st head carrier extent ->
      transport_box engine st id comp names level family face
        (Operands.force_operand st extent)
        (Operands.force_operand st walls)
        (Operands.force_operand st bottom)
  | Term.VDef
      (elim, [ Term.EApp i; Term.EApp path; Term.EApp y; Term.EApp x; _; _ ]) as
    value
    when rest = [] && elim >= 0 && elim = st.faces.path_elim
         && st.call_inference = Term.Unique
         && can_transport st names ~transport:id ~composition:st.faces.hcomp ->
      transport_edge engine st id names size head parameters ~level ~face ~value
        ~i ~path ~x ~y arguments
  | other -> stuck_transport id arguments face other

(* The boundary clause generated by Agda's defineKanOperationD for an
   interval constructor has two fixed walls when both endpoints are
   nullary points. Keep the old edge on the transport face by requiring
   that face to be empty or already covered by an endpoint. *)
and transport_edge (engine : Operands.engine) st id names size head parameters
    ~level ~face ~value ~i ~path ~x ~y arguments =
  let stuck () = stuck_transport id arguments face value in
  let force op = engine.force st (Operands.force_operand st op) in
  let data = Term.VDef (head, parameters) in
  let rec payload ty args =
    match (engine.force st ty, args) with
    | Term.VPi (_, _, body), a :: (_ :: _ as rest) ->
        payload (engine.instantiate st body a) rest
    | Term.VPi (_, Term.VSort (Term.VUniverse l), _), [ a ] -> Some (l, a)
    | _ -> None
  in
  let covered i =
    match (i, face) with
    | Term.VRigid (_, []), _ ->
        Interval.interval_endpoint st face = Some Term.Interval_zero
    | _, Term.VRigid (a, []) -> (
        match Interval.interval_view st i with
        | Interval.Interval_complement (Term.VRigid (b, [])) -> a = b
        | _ -> false)
    | _ -> false
  in
  match (force path, force i) with
  | Term.VCon (c, [ arg ]), i
    when covered i
         && Paths.suspension_edge st head = This c
         && not (Readback.mentions_parent engine st size data) -> (
      match
        payload (Term.global st head).type_value
          (Operands.arguments_of st parameters)
      with
      | None -> stuck ()
      | Some (l, a) ->
          Term.enter st;
          let const = Fields.constant_line in
          let moved =
            engine.apply_global st id
              [ const l; const a; face; Operands.force_operand st arg ]
          in
          let edge = Term.VCon (c, [ { Term.operand_raw = moved } ]) in
          let level =
            engine.apply st level (Term.VDef (names.endpoints.one, []))
          in
          let x = force x and y = force y in
          let bottom =
            engine.apply_global st st.faces.path_elim
              [ level; const data; x; y; edge; i ]
          in
          let neg = engine.apply_global st names.negation [ i ] in
          let extent = engine.apply_global st names.endpoints.max [ neg; i ] in
          let side v =
            Term.VLam
              ( { (Term.explicit "o") with irrelevant = true },
                { Term.body = Term.Var 1; env = [ { Term.operand_raw = v } ] }
              )
          in
          let walls =
            engine.apply_global st st.faces.union
              [ level; neg; i; side data; side x; side y ]
          in
          let result =
            engine.apply_global st st.faces.hcomp
              [ level; data; extent; const walls; bottom ]
          in
          st.depth <- st.depth - 1;
          result)
  | _ -> stuck ()

and can_transport_box engine st names ~transport ~composition ~face extent =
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

and can_transport st names ~transport ~composition =
  composition >= 0
  && composition = st.Term.faces.hcomp
  && transport = st.faces.transport
  && st.operand_capture = None
  && (not (Operands.rewriting_active st))
  && Interval.path_transport_ready st names
  && (not (Term.global st composition).sealed)
  && not (Term.global st transport).sealed

and try_uniform_glue ?(eliminate = false) ?(unglue = false)
    (engine : Operands.engine) st id names size line ~face ~base =
  match line with
  | Term.VDef
      (head, [ Term.EApp a; Term.EApp sides; Term.EApp phi; Term.EApp ty; _ ])
    when (not unglue) && head >= 0 && head = st.Term.faces.hcomp
         && st.transp_proof && size > 0 && size < 4096
         && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && Interval.path_transport_ready st names -> (
      match engine.force st (Operands.force_operand st ty) with
      | Term.VSort (Term.VUniverse la) ->
          Term.enter st;
          let phi = Operands.force_operand st phi
          and sides = Operands.force_operand st sides
          and a = Operands.force_operand st a in
          let result =
            if
              (not eliminate)
              && Interval.interval_endpoint st face = Some Term.Interval_zero
            then
              Glue.uniform_universe engine st id names size la phi sides a base
            else None
          in
          let result =
            match result with
            | Some _ -> result
            | None ->
                Eval_fibres.transport ~system:Universe engine st id names size
                  la phi sides a face base ~eliminate
          in
          st.depth <- st.depth - 1;
          result
      | _ -> None)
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
    when head >= 0 && not eliminate -> (
      let equiv = Operands.force_operand st equiv in
      let side = Operands.force_operand st side in
      let phi = Operands.force_operand st phi in
      let a = Operands.force_operand st a in
      let lt = Operands.force_operand st lt in
      let la = Operands.force_operand st la in
      match st.globals.(head).definition with
      | Term.Primitive (Term.Kan (Term.Glue_type kit, other))
        when other = names && st.operand_capture = None
             && (not (Operands.rewriting_active st))
             && Interval.path_transport_ready st names ->
          Term.enter st;
          let result =
            if unglue then None
            else
              Glue.transport_uniform_glue engine st names size kit la lt a phi
                side equiv face base
          in
          let result =
            match result with
            | Some _ -> result
            | None ->
                Eval_fibres.transport engine st id names size la phi side a face
                  base
                  ~system:(Glue (kit, lt, equiv))
                  ~eliminate:unglue
          in
          st.depth <- st.depth - 1;
          result
      | _ -> None)
  | _ -> None

and transport_path_at engine st id names size line ~level ~face ~base point rest
    arguments =
  match line with
  | Term.VDef (p, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp _ ])
    when p = st.Term.faces.path ->
      let y = Operands.force_operand st y in
      let x = Operands.force_operand st x in
      let family = Operands.force_operand st family in
      transport_path engine st id names size level family x y face base point
        rest
  | _ -> stuck_transport id arguments face line

(* Agda's compData distributes transport over a homogeneous composition
   of a higher inductive type. Require a visible path constructor and
   bound both the constructor scan and the telescope of each candidate. *)
and is_hit_box (engine : Operands.engine) st data carrier extent =
  (* Comparing mapped walls over several coordinates still requires
     restricting their systems on each face. Admit one coordinate. *)
  let rec coordinate fuel v =
    if fuel = 0 then -1
    else (
      Term.tick st;
      match engine.force st v with
      | Term.VRigid (i, []) -> i
      | value -> (
          match Interval.interval_view st value with
          | Interval.Interval_complement (Term.VRigid (i, [])) -> i
          | Interval.Interval_join (x, _) | Interval.Interval_meet (x, _) ->
              coordinate (fuel - 1) x
          | _ -> -1))
  in
  let single v =
    match engine.force st v with
    | Term.VRigid (_, []) -> true
    | value -> (
        match Interval.interval_view st value with
        | Interval.Interval_complement (Term.VRigid (_, [])) -> true
        | _ ->
            let i = coordinate 32 value in
            i >= 0 && Function.endpoint_faces engine st i value)
  in
  let rec path n = function
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        path (n - 1) body
    | result -> (
        match Term.spine4 result with
        | Term.Applied4 (Term.Def p, _, _, _, _) ->
            n = 0 && p = st.Term.faces.path
        | _ -> false)
  in
  let info = Term.datatype_info st data in
  match engine.force st (Operands.force_operand st carrier) with
  | Term.VDef (head, params)
    when head = data
         && (not (Term.global st data).sealed)
         && info.defined && (not info.record) && info.indices = 0
         && info.parameters > 0 && info.parameters <= 32
         && Array.length info.constructors <= 32
         && List.compare_length_with params info.parameters = 0
         && single (Operands.force_operand st extent)
         && List.for_all (function Term.EApp _ -> true | _ -> false) params ->
      Array.exists
        (fun edge ->
          Term.tick st;
          let con = Term.constructor_info st edge in
          let n = con.parameters + con.fields in
          n <= 64
          && (not (Term.global st edge).sealed)
          && path n (Term.global st edge).type_)
        info.constructors
  | _ -> false

(* Agda's [compData] transports a box by mapping the same transport
   over its walls and base. Preserve the original composition extent. *)
and transport_box (engine : Operands.engine) st id comp (names : Term.kan_names)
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

(* Agda's [doPathPKanOp] transports a dependent path by composing
   at the observed point j. Keep the original base on the transport
   face and follow the two endpoint lines on ~ j and j. *)
and transport_path (engine : Operands.engine) st id (names : Term.kan_names)
    size level family x y face base j rest =
  Term.charge st size;
  let close = Lines.abstract_line engine st size in
  let b = Build.create () in
  let cap = Build.capture b in
  let x = cap (close x) and y = cap (close y) and family = cap (close family) in
  let j = cap j and phi = cap face and l = cap level and base = cap base in
  let zero = Build.global names.Term.endpoints.zero in
  let neg = Build.global names.negation <@> j in
  let join a c = Build.global names.endpoints.max <@> a <@> c in
  let ty i = family <@> i <@> j in
  let start =
    Build.applied
      (Build.global st.Term.faces.path_elim)
      [ l <@> zero; family <@> zero; x <@> zero; y <@> zero; base; j ]
  in
  let side v = Build.lambda ~irrelevant:true "o" (fun _ -> v) in
  let walls =
    Build.lambda "i" (fun i ->
        let combine a c u v =
          Build.applied
            (Build.global st.faces.union)
            [ l <@> i; a; c; side (ty i); u; v ]
        in
        combine phi (join neg j) (side start)
          (combine j neg (side (y <@> i)) (side (x <@> i))))
  in
  let env = Build.environment b in
  let run v = engine.eval st env (v 0) in
  Faces.heterogeneous_composition engine st ~transport:id
    ~composition:st.faces.hcomp names level
    (run (Build.lambda "i" ty))
    (run (join phi (join neg j)))
    (run walls) (run start) rest
