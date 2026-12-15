module Build = Eval_operands.Build

let ( <@> ) = Eval_operands.( <@> )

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
let rec transport (engine : Eval_operands.engine) st id (names : Term.kan_names)
    level family face base rest arguments =
  Eval_limits.with_line_bounds st (fun () ->
      reduce_transport engine st id names level family face base rest arguments)

and reduce_transport (engine : Eval_operands.engine) st id
    (names : Term.kan_names) level family face base rest arguments =
  Term.tick st;
  let face = engine.force st face in
  let stuck line = Eval_interval.interval_stuck id arguments [ face; line ] in
  match Eval_interval.interval_endpoint st face with
  | Some Term.Interval_one -> engine.apply_all st base rest
  | _ -> (
      let source = engine.force st family in
      match
        Eval_fields.projected_family st (Eval_fields.interior_family st source)
      with
      | family
        when st.operand_capture = None
             && (not (Eval_operands.rewriting_active st))
             && Eval_fields.applied_record_family st family ->
          stuck family
      | family
        when match family with
             | Term.VLam _ -> true
             | Term.VDef (head, _) -> Eval_interval.awaits_arguments st head
             | _ -> false -> (
          (* No live rigid variable of [family] is at [size] or above, so a
             variable there is fresh, and quotation at [size + 1] abstracts
             it. *)
          let #(size, line) = engine.open_record_line st family in
          (* A path projection can expose a composition of universes. Demand
             the transported point only when it supplies the type line.
             Ordinary projections keep the path's endpoints for conversion. *)
          let line =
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
                   && (not (Eval_operands.rewriting_active st))
                   && Eval_interval.interval_endpoint st face
                      = Some Term.Interval_zero
                   &&
                   match Eval_operands.force_operand st path with
                   | Term.VDef (head, spine) ->
                       head >= 0
                       && Eval_interval.path_transport engine st head spine
                   | _ -> false ->
                let point = Eval_operands.force_operand st point in
                let path = Eval_operands.force_operand st path in
                Term.enter st;
                let projected =
                  engine.project st
                    (engine.apply st path point)
                    field projection
                in
                st.depth <- st.depth - 1;
                projected
            | _ -> line
          in
          match Eval_function.transport_line engine st names size line with
          | `Base -> engine.apply_all st base rest
          | `Glue (kit, la, lt, a, side, equiv)
            when Eval_interval.interval_endpoint st face
                 = Some Term.Interval_zero ->
              Term.enter st;
              let result =
                Eval_glue.transport_glue engine st id names size kit family la
                  lt a side equiv base
              in
              st.depth <- st.depth - 1;
              engine.apply_all st result rest
          | `Universe (la, sides, a)
            when Eval_interval.interval_endpoint st face
                 = Some Term.Interval_zero ->
              Term.enter st;
              let result =
                Eval_glue.transport_universe engine st id names size la sides a
                  base
              in
              st.depth <- st.depth - 1;
              engine.apply_all st result rest
          | `Glue _ | `Universe _ -> stuck line
          | `Function (binder, domain, codomain) -> (
              match rest with
              | argument :: rest ->
                  engine.apply_all st
                    (Eval_function.transport_function engine st id names size
                       level binder.Term.transport_levels face base domain
                       codomain argument)
                    rest
              | [] ->
                  (* Upstream keeps the transport of a function unreduced
                     until it is applied, and its type-directed conversion
                     applies it to a fresh variable. agx's conversion is
                     untyped, so the transport is a lambda that applies it. *)
                  Term.VLam
                    ( binder,
                      {
                        Term.env =
                          [
                            {
                              Term.operand_raw =
                                Term.VDef (id, Term.spine_of arguments);
                            };
                          ];
                        Term.body = Term.App (Term.Var 1, Term.Var 0);
                      } ))
          | `Data (head, parameters) -> (
              match engine.force st base with
              | Term.VCon (constructor, fields) as base -> (
                  match
                    Eval_paths.transport_constructor engine st id names size
                      face source head parameters constructor fields
                  with
                  | `Base -> engine.apply_all st base rest
                  | `Moved value -> engine.apply_all st value rest
                  | `Stuck reason -> stuck reason)
              | Term.VDef
                  ( comp,
                    [
                      Term.EApp bottom;
                      Term.EApp walls;
                      Term.EApp extent;
                      Term.EApp carrier;
                      Term.EApp _;
                    ] )
                when rest = [] && comp >= 0 && comp = st.faces.hcomp
                     && id = st.faces.transport && st.operand_capture = None
                     && (not (Eval_operands.rewriting_active st))
                     && Eval_interval.path_transport_ready st names
                     && (not (Term.global st comp).sealed)
                     && (not (Term.global st id).sealed)
                     && Eval_interval.interval_endpoint st face
                        = Some Term.Interval_zero
                     && is_hit_box engine st head carrier extent ->
                  transport_box engine st id comp names level family face
                    (Eval_operands.force_operand st extent)
                    (Eval_operands.force_operand st walls)
                    (Eval_operands.force_operand st bottom)
              | other -> stuck other)
          | `Stuck when rest = [] -> (
              match line with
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
                when head >= 0 -> (
                  let equiv = Eval_operands.force_operand st equiv in
                  let side = Eval_operands.force_operand st side in
                  let phi = Eval_operands.force_operand st phi in
                  let a = Eval_operands.force_operand st a in
                  let lt = Eval_operands.force_operand st lt in
                  let la = Eval_operands.force_operand st la in
                  match st.globals.(head).definition with
                  | Term.Primitive (Term.Kan (Term.Glue_type kit, other))
                    when other = names && st.operand_capture = None
                         && (not (Eval_operands.rewriting_active st))
                         && Eval_interval.path_transport_ready st names -> (
                      Term.enter st;
                      let result =
                        Eval_glue.transport_uniform_glue engine st names size
                          kit la lt a phi side equiv face base
                      in
                      st.depth <- st.depth - 1;
                      match result with Some v -> v | None -> stuck line)
                  | _ -> stuck line)
              | _ -> stuck line)
          | `Stuck
            when rest <> [] && Eval_interval.path_transport_ready st names -> (
              match (line, rest) with
              | ( Term.VDef
                    ( p,
                      [
                        Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp _;
                      ] ),
                  j :: rest )
                when p = st.faces.path ->
                  let y = Eval_operands.force_operand st y in
                  let x = Eval_operands.force_operand st x in
                  let family = Eval_operands.force_operand st family in
                  transport_path engine st id names size level family x y face
                    base j rest
              | _ -> stuck line)
          | `Stuck -> stuck line)
      | family -> stuck family)

(* Keep this rule to one wall over a unary type parameter, optionally
   preceded by its universe level. More general extents would require
   comparing mapped systems on their faces for applied carriers. *)
and is_hit_box (engine : Eval_operands.engine) st data carrier extent =
  let rec path n = function
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        path (n - 1) body
    | Term.App (Term.App (Term.App (Term.App (Term.Def p, _), _), _), _) ->
        n = 0 && p = st.Term.faces.path
    | _ -> false
  in
  let info = Term.datatype_info st data in
  let coordinates = function
    | Term.VRigid (_, []) -> true
    | v -> (
        match Eval_interval.interval_view st v with
        | Eval_interval.Interval_complement (Term.VRigid (_, [])) -> true
        | _ -> false)
  in
  let unary =
    match (Term.global st data).type_ with
    | Term.Pi (_, Term.Sort (Term.Universe _), Term.Sort (Term.Universe _)) ->
        true
    | Term.Pi
        ( _,
          Term.Def l,
          Term.Pi (_, Term.Sort (Term.Universe _), Term.Sort (Term.Universe _))
        ) ->
        l = Term.level_type
    | _ -> false
  in
  match engine.force st (Eval_operands.force_operand st carrier) with
  | Term.VDef (head, params)
    when head = data && unary
         && Array.length info.constructors = 2
         && List.compare_length_with params info.parameters = 0
         && coordinates
              (engine.force st (Eval_operands.force_operand st extent)) ->
      let point = info.constructors.(0) and edge = info.constructors.(1) in
      let con = Term.constructor_info st edge in
      let n = con.parameters + con.fields in
      (Term.constructor_info st point).fields = 1
      && (not (Term.global st point).sealed)
      && (not (Term.global st edge).sealed)
      && n <= 64
      && path n (Term.global st edge).type_
  | _ -> false

(* Agda's [compData] transports a box by mapping the same transport
   over its walls and base. Preserve the original composition extent. *)
and transport_box (engine : Eval_operands.engine) st id comp
    (names : Term.kan_names) level family face extent walls bottom =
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
and transport_path (engine : Eval_operands.engine) st id
    (names : Term.kan_names) size level family x y face base j rest =
  Term.charge st size;
  let close = Eval_function.abstract_line engine st size in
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
  Eval_faces.heterogeneous_composition engine st ~transport:id
    ~composition:st.faces.hcomp names level
    (run (Build.lambda "i" ty))
    (run (join phi (join neg j)))
    (run walls) (run start) rest
