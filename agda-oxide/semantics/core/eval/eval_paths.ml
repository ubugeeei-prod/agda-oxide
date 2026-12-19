module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Operands = Eval_operands
module Readback = Eval_readback
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* Only a saturated primitive on a PathP carrier can be observed
   at a point this way. Never reinterpret a projection spine. *)
let path_composition st head spine =
  match
    (st.Term.globals.(head).Term.definition, Operands.observed_spine st spine)
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)),
      [
        Term.EApp _;
        Term.EApp _;
        Term.EApp _;
        Term.EApp { Term.operand_raw = Term.VDef (p, [ _; _; _; _ ]) };
        Term.EApp _;
      ] ) ->
      p = st.faces.path && st.faces.path_elim >= 0 && st.faces.union >= 0
  | _ -> false

(* Retain the interval arguments in the same order as ordinary fields,
   newest first. At a face, path application has already selected the
   specified endpoint instead of leaving this constructor in the interior. *)
type constructor_faces =
  | Line_faces of Term.value * Term.value * Term.value
  | Square_faces of Term.value * Term.value
  | Higher_faces of Term.operand list

let direct_path_constructor st = function
  | Term.VDef
      ( head,
        [
          Term.EApp (j as j_operand);
          Term.EApp path;
          Term.EApp y;
          Term.EApp x;
          _;
          _;
        ] )
    when st.Term.globals.(head).Term.definition = Term.Primitive Term.Path_apply
    -> (
      let j = Operands.force_operand st j in
      let path = Operands.force_operand st path in
      let y = Operands.force_operand st y in
      let x = Operands.force_operand st x in
      match Operands.observed st path with
      | Term.VCon (id, fields) ->
          Some (id, j_operand :: fields, Line_faces (j, x, y))
      | Term.VDef
          ( inner,
            [
              Term.EApp (i as i_operand);
              Term.EApp { Term.operand_raw = Term.VCon (id, fields) };
              _;
              _;
              _;
              _;
            ] )
        when inner = head ->
          let i = Operands.force_operand st i in
          Some (id, j_operand :: i_operand :: fields, Square_faces (i, j))
      | Term.VDef (inner, [ Term.EApp k; Term.EApp path; _; _; _; _ ])
        when inner = head ->
          (* Walk towards the constructor, collecting coordinates in source
             order. Only the branch environment stores them newest first. *)
          let path = Operands.force_operand st path in
          let rec collect coordinates = function
            | Term.VDef (id, [ Term.EApp i; Term.EApp path; _; _; _; _ ])
              when id = head ->
                let path = Operands.force_operand st path in
                Term.tick st;
                collect (i :: coordinates) path
            | Term.VCon (id, fields) ->
                Some
                  ( id,
                    List.rev_append coordinates fields,
                    Higher_faces coordinates )
            | _ -> None
          in
          collect [ k; j_operand ] path
      | _ -> None)
  | _ -> None

(* Restrict the suspension rules to two distinct nullary points and
   one interval constructor carrying a direct type parameter. Loops
   and dependent boundaries retain their existing conversion rules. *)
let suspension_edge st head =
  let data = Term.datatype_info st head in
  let point p =
    let c = Term.constructor_info st p in
    c.datatype = head && c.fields = 0 && not (Term.global st p).sealed
  in
  let rec field n = function
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        field (n - 1) body
    | Term.Pi (binder, Term.Var 0, body)
      when n = 0 && not (binder.erased || binder.irrelevant) -> (
        match Term.spine4 body with
        | Term.Applied4 (Term.Def p, _, _, Term.Con a, Term.Con b) ->
            p = st.faces.path && a <> b && point a && point b
        | _ -> false)
    | _ -> false
  in
  if
    Array.length data.constructors <> 3
    || data.parameters > 2 || data.parameters = 0
    || (Term.global st head).sealed
  then Null
  else
    let edge = data.constructors.(2) in
    let info = Term.constructor_info st edge in
    if
      info.fields = 1
      && info.parameters = data.parameters
      && (not (Term.global st edge).sealed)
      && field data.parameters (Term.global st edge).type_
    then This edge
    else Null

(* A defined datatype without indices that is neither a record nor
   sealed. Its Kan operations are its own. *)
let plain_data st head =
  head >= 0
  && (not (Term.global st head).Term.sealed)
  &&
  match (Term.global st head).Term.definition with
  | Term.Datatype
      { Term.indices = 0; Term.record = false; Term.defined = true; _ } ->
      true
  | _ -> false

(* Upstream's [compData] transports a point constructor field by field.
   Instantiate only its parameters at the fresh point. Each field whose
   transport is the identity stays arbitrary when checking later domains. *)
let transport_constructor (engine : Operands.engine) st id
    (names : Term.kan_names) size face source head parameters constructor fields
    =
  let info = Term.constructor_info st constructor in
  let entry = Term.global st constructor in
  (* A bare [λ i → D i] can eta-contract to [D], whose transport
     stays neutral. For nested fields, require a constant family,
     an explicit path elimination or a reversed coordinate. *)
  let explicit_line () =
    match source with
    | Term.VLam
        (_, { Term.body = Term.App (_, Term.App (Term.Def inv, Term.Var 0)); _ })
      ->
        inv >= 0 && inv = names.Term.negation
    | Term.VLam (_, closure) -> (
        match Fields.captured_path st closure.env closure.body with
        | This (Term.VLam _) -> true
        | _ ->
            not
              (Readback.mentions_parent engine st size
                 (Term.VDef (head, parameters))))
    | _ -> false
  in
  (* Read direct parameter positions before substitution. Recover the
     field universe from its own arrow, or from the datatype result
     for an unchanged recursive application. *)
  let rec follow n type_ args =
    Term.tick st;
    match (engine.force st type_, args) with
    | Term.VSort (Term.VUniverse level), [] when n = 0 ->
        Some (level, Term.VDef (head, parameters))
    | Term.VPi (_, sort, _), arg :: _ when n = 0 -> (
        match engine.force st sort with
        | Term.VSort (Term.VUniverse level) -> Some (level, arg)
        | _ -> None)
    | Term.VPi (_, _, body), arg :: rest when n > 0 ->
        follow (n - 1) (engine.instantiate st body arg) rest
    | _ -> None
  in
  let parameter index =
    if index < 0 || index >= info.Term.parameters then None
    else
      follow
        (info.parameters - index - 1)
        entry.Term.type_value
        (Operands.arguments_of st parameters)
  in
  let rec telescope n type_ =
    match type_ with
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        telescope (n - 1) body
    | _ -> type_
  in
  let move domain field =
    let moved level arg =
      Term.enter st;
      let moved =
        Function.transport_field engine st id size face level arg field
      in
      st.Term.depth <- st.depth - 1;
      `Moved (Term.VCon (constructor, [ { Term.operand_raw = moved } ]))
    in
    match telescope info.parameters entry.type_ with
    | Term.Pi (_, Term.Var index, _) -> (
        match parameter index with
        | Some (level, arg) -> moved level arg
        | None -> `Stuck domain)
    | Term.Pi _
      when st.operand_capture = None
           && (not (Operands.rewriting_active st))
           && explicit_line () -> (
        (* Instantiate the nested datatype's own sort to obtain the level
           of this field, keeping the moving parameters in the line. *)
        match Function.transport_line engine st names size domain with
        | `Data (owner, spine) when owner <> head -> (
            let args = Operands.arguments_of st spine in
            match
              follow (List.length args) (Term.global st owner).Term.type_value
                args
            with
            | Some (level, _) -> moved level domain
            | None -> `Stuck domain)
        | _ -> `Stuck domain)
    | _ -> `Stuck domain
  in
  (* In a product the second domain skips the first field. In a list
     the tail must repeat every parameter in declaration order. The
     result skips both fields. Neither case needs a dependent filler. *)
  let move_pair domain env first second =
    let rec original offset n = function
      | Term.App (fn, Term.Var index) when n > 0 && index = offset ->
          Term.tick st;
          original (offset + 1) (n - 1) fn
      | Term.Def target -> n = 0 && target = head
      | _ -> false
    in
    let last = function
      | Term.Var j when j > 0 -> parameter (j - 1)
      | t when original 1 info.parameters t ->
          follow info.parameters (Term.global st head).Term.type_value
            (Operands.arguments_of st parameters)
      | _ -> None
    in
    let initial x = function
      | Term.Var i -> parameter i
      | Term.Proj (Term.Var _, _, _) when explicit_line () -> (
          (* The module parameter is fixed but transport of a value in
             its projected type need not be the identity. *)
          match domain with
          | Term.VRigid (slot, [ Term.EProj _ ]) when slot < size -> (
              match x.Term.transport_levels with
              | Term.Closed_levels (d, _) -> Some (Term.VLevel (d, []), domain)
              | Term.Open_levels (d, _) -> Some (engine.eval st env d, domain)
              | Term.Unknown_levels -> None)
          | _ -> None)
      | _ -> None
    in
    match telescope info.parameters entry.type_ with
    | Term.Pi (x, first_type, Term.Pi (y, next, target))
      when (not (x.Term.erased || x.irrelevant || y.erased || y.irrelevant))
           && original 2 info.parameters target -> (
        match (initial x first_type, last next) with
        | Some (l, a), Some (m, b) ->
            Term.enter st;
            let first =
              Function.transport_field engine st id size face l a first
            in
            let second =
              Function.transport_field engine st id size face m b second
            in
            st.Term.depth <- st.depth - 1;
            `Moved
              (Term.VCon
                 ( constructor,
                   [
                     { Term.operand_raw = second }; { Term.operand_raw = first };
                   ] ))
        | _ -> `Stuck domain)
    | _ -> `Stuck domain
  in
  let rec check level type_ remaining =
    Term.tick st;
    match engine.force st type_ with
    | Term.VPi (binder, domain, codomain) when remaining > 0 -> (
        let domain = engine.force st domain in
        match Function.transport_line engine st names level domain with
        | `Base ->
            check (level + 1)
              (engine.instantiate st codomain (Term.VRigid (level, [])))
              (remaining - 1)
        | _ -> (
            match (domain, fields) with
            | Term.VFlex _, _ -> `Stuck domain
            (* A pending definition can block a direct parameter just
               like a rigid index. Keep that blocker on the transported
               field. A live meta must still block the whole call. *)
            | Term.VBlocked (_, _, blocker), _
              when info.fields <> 1
                   || blocker <> Term.rigid
                      && not
                           (Term.is_undefined blocker
                           &&
                           match telescope info.parameters entry.type_ with
                           | Term.Pi (_, Term.Var _, _) -> true
                           | _ -> false) ->
                `Stuck domain
            | _, [ field ] when not (binder.Term.erased || binder.irrelevant)
              -> (
                match
                  engine.force st
                    (engine.instantiate st codomain (Term.VRigid (level, [])))
                with
                | Term.VDef (target, _) when target = head -> move domain field
                | _ -> `Stuck domain)
            | _, [ second; first ]
              when st.operand_capture = None
                   && not (Operands.rewriting_active st) ->
                move_pair domain codomain.env first second
            | _ -> `Stuck domain))
    | Term.VDef (target, _) when target = head && remaining = 0 -> `Base
    | other -> `Stuck other
  in
  (* At a fixed family parameter, a natural first field transports
     constantly. Open the next domain at the actual number and move
     the payload at the universe recorded on that arrow. Its context
     may be larger than the line's, so close over the values directly. *)
  let indexed_payload type_ =
    let rec fixed = function
      | [] -> true
      | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
        when i >= 0 && i < size ->
          Term.tick st;
          fixed rest
      | Term.EApp { Term.operand_raw = Term.VLevel (_, []) } :: rest ->
          Term.tick st;
          fixed rest
      | _ -> false
    in
    match (fields, engine.force st type_) with
    | [ payload; index ], Term.VPi (first, input, body)
      when st.nat_suc >= 0
           && (not (first.Term.irrelevant || first.erased))
           && st.operand_capture = None
           && (not (Operands.rewriting_active st))
           && fixed (Operands.observed_spine st parameters) -> (
        match engine.force st input with
        | Term.VDef (nat, [])
          when nat = (Term.constructor_info st st.nat_suc).Term.datatype -> (
            match
              engine.force st
                (engine.instantiate st body (Operands.force_operand st index))
            with
            | Term.VPi
                ( binder,
                  (Term.VRigid (_, [ Term.EApp _; Term.EProj _ ]) as domain),
                  result )
              when not (binder.Term.erased || binder.irrelevant) -> (
                let move level =
                  let constant v =
                    Term.VLam
                      ( Term.explicit "i",
                        {
                          Term.env = [ { Term.operand_raw = v } ];
                          Term.body = Term.Var 1;
                        } )
                  in
                  Term.enter st;
                  let value =
                    engine.apply_global st id
                      [
                        constant level;
                        constant domain;
                        face;
                        Operands.force_operand st payload;
                      ]
                  in
                  st.depth <- st.depth - 1;
                  Some
                    (Term.VCon
                       (constructor, [ { Term.operand_raw = value }; index ]))
                in
                match binder.transport_levels with
                | Term.Closed_levels (d, _) -> move (Term.VLevel (d, []))
                | Term.Open_levels (d, _) ->
                    move (engine.eval st result.Term.env d)
                | Term.Unknown_levels -> None)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  (* With fixed global parameters, the middle field has a constant
     domain but transport can still move it. At extent zero, its filler
     at i transports at extent ~i. Feed that filler to the final domain. *)
  let recursive_payload type_ =
    let relevant b = not (b.Term.erased || b.irrelevant) in
    let rec point n = function
      | Term.App (fn, _) when n > 0 ->
          Term.tick st;
          point (n - 1) fn
      | Term.Def target -> n = 0 && target = head
      | _ -> false
    in
    (* The payload transport remains neutral. In particular, do not
       recurse into both branches of a shared binary tree. *)
    let rec indexed n = function
      | Term.App (fn, _) when n < 32 ->
          Term.tick st;
          indexed (n + 1) fn
      | Term.Def id -> (
          match (Term.global st id).Term.definition with
          | Term.Datatype data ->
              data.indices > 0 && n = data.parameters + data.indices
          | _ -> false)
      | _ -> false
    in
    match (fields, engine.force st type_) with
    | [ proof; tail; index ], Term.VPi (first, input, body)
      when relevant first && st.operand_capture = None
           && (not (Operands.rewriting_active st))
           && names.Term.negation >= 0
           && Interval.interval_endpoint st face = Some Term.Interval_zero
           && List.for_all
                (function
                  | Term.EApp { Term.operand_raw = Term.VDef (_, []) } ->
                      Term.tick st;
                      true
                  | _ -> false)
                (Operands.observed_spine st parameters)
           && Function.transport_line engine st names size
                (engine.force st input)
              = `Base -> (
        match
          engine.force st
            (engine.instantiate st body (Operands.force_operand st index))
        with
        | Term.VPi
            ( ({ Term.transport_levels = Term.Closed_levels (d, _); _ } as middle),
              (Term.VDef (recursive, _) as domain),
              {
                Term.env;
                body =
                  Term.Pi
                    ( ({ Term.transport_levels = Term.Closed_levels (e, _); _ }
                       as last),
                      (Term.App (fn, Term.Var 0) as payload),
                      target );
              } )
          when recursive = head && relevant middle && relevant last
               && point info.parameters target
               && indexed 1 fn ->
            let b = Build.create () in
            let cap = Build.capture b in
            let level u = cap (Term.VLevel (u, [])) in
            let const v = Build.lambda "i" (fun _ -> v) in
            let family =
              cap (Term.VLam (Term.explicit "x", { Term.env; body = payload }))
            in
            let phi = cap face
            and tail = cap (Operands.force_operand st tail) in
            let move =
              Build.global id <@> const (level d) <@> const (cap domain)
            in
            let line =
              Build.lambda "i" (fun i ->
                  let neg = Build.global names.negation <@> i in
                  family <@> (move <@> neg <@> tail))
            in
            let move_payload =
              Build.global id <@> const (level e) <@> line <@> phi
            in
            let env = Build.environment b in
            Term.enter st;
            let tail = engine.eval st env ((move <@> phi <@> tail) 0) in
            let proof =
              engine.apply st
                (engine.eval st env (move_payload 0))
                (Operands.force_operand st proof)
            in
            st.depth <- st.depth - 1;
            Some
              (Term.VCon
                 ( constructor,
                   [
                     { Term.operand_raw = proof };
                     { Term.operand_raw = tail };
                     index;
                   ] ))
        | _ -> None)
    | _ -> None
  in
  let payload type_ =
    match fields with
    | [ _; _; _ ] -> recursive_payload type_
    | _ -> indexed_payload type_
  in
  let rec open_parameters type_ = function
    | [] -> (
        match payload type_ with
        | Some value -> `Moved value
        | None -> check (size + 1) type_ info.fields)
    | argument :: rest -> (
        Term.tick st;
        match engine.force st type_ with
        | Term.VPi (_, _, body) ->
            open_parameters (engine.instantiate st body argument) rest
        | other -> `Stuck other)
  in
  if
    info.datatype = head
    && info.parameters = List.length parameters
    && info.fields = List.length fields
    && not (Term.global st constructor).Term.sealed
  then open_parameters entry.type_value (Operands.arguments_of st parameters)
  else `Stuck (Term.VDef (head, parameters))
