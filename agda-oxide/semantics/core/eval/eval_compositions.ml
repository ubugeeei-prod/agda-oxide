module Limits = Eval_limits
module Operands = Eval_operands
module Build = Operands.Build

let ( <@> ) = Build.( <@> )

type kit = { hcomp : int; transport : int; union : int; names : Term.kan_names }

let transport_ready st comp names =
  comp >= 0 && comp = st.Term.faces.hcomp && st.faces.transport >= 0
  && (not (Term.global st comp).sealed)
  && (not (Term.global st st.faces.transport).sealed)
  &&
  match (Term.global st st.faces.transport).definition with
  | Term.Primitive (Term.Kan (Term.Transport, other)) -> other = names
  | _ -> false

let data_level (engine : Operands.engine) st head params =
  let rec apply ty args =
    Term.tick st;
    match (engine.force st ty, args) with
    | Term.VPi (_, _, body), x :: xs -> apply (engine.instantiate st body x) xs
    | Term.VSort (Term.VUniverse level), [] -> This level
    | _ -> Null
  in
  apply (Term.global st head).type_value (Operands.arguments_of st params)

(* A nondependent function between applications of the same HIT
   can be composed before applying its final argument. *)
let arrow_level (engine : Operands.engine) st data domain body =
  let level v =
    match engine.force st v with
    | Term.VDef (head, (_ :: _ as params))
      when head = data
           && List.compare_length_with params 8 <= 0
           && List.compare_length_with params
                (Term.datatype_info st data).parameters
              = 0
           && List.for_all (function Term.EApp _ -> true | _ -> false) params ->
        data_level engine st head params
    | _ -> Null
  in
  if Term.free_in 0 body.Term.body then Null
  else
    match level domain with
    | Null -> Null
    | This a -> (
        match
          level (engine.instantiate st body (Term.VDef (Term.erased, [])))
        with
        | Null -> Null
        | This b -> This (Eval_levels.level_maximum engine st a b))

(* A dependent split into a path or a family F x with a closed
   universe can use a constant level along the input filler. *)
let motive_level (engine : Operands.engine) st data x = function
  | Term.VDef
      ( p,
        [
          _; _; _; Term.EApp { Term.operand_raw = Term.VLevel (_, []) as level };
        ] )
    when p = st.Term.faces.path ->
      This level
  | Term.VBlocked (f, [ Term.EApp arg ], blocker)
    when blocker = Term.rigid && f >= 0
         && (not (Term.global st f).sealed)
         && Operands.force_operand st arg == x -> (
      match engine.force st (Term.global st f).type_value with
      | Term.VPi (_, Term.VDef (d, []), ty)
        when d = data && not (Term.free_in 0 ty.body) -> (
          match engine.force st (engine.instantiate st ty x) with
          | Term.VSort (Term.VUniverse (Term.VLevel (_, []) as level)) ->
              This level
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* Specialize only the environment of a universe side. A side may
   capture previous fillers which unfold into large terms when read
   back under fresh binders. Preserve its code and specialize calls
   only if one of their arguments actually changes. *)
let specialize ?(limit = 32768) (engine : Operands.engine) st size point system
    =
  let exception Unsupported in
  let fuel = ref limit in
  let cache = lazy (Array.make 2048 None) in
  let rec visit depth value =
    if depth > 128 || !fuel = 0 then raise Unsupported;
    decr fuel;
    Term.tick st;
    match value with
    | Term.VRigid (k, []) when k = size -> point
    | Term.VRigid (_, [])
    | Term.VLit _
    | Term.VLevel (_, [])
    | Term.VCon (_, [])
    | Term.VDef (_, []) ->
        value
    | _ when !fuel > limit - 64 -> node (depth + 1) value
    | _ -> (
        let table = Lazy.force cache in
        let slot = Hashtbl.hash value land 2047 in
        match table.(slot) with
        | Some (v, result) when v == value -> result
        | _ ->
            let result = node (depth + 1) value in
            table.(slot) <- Some (value, result);
            result)
  and node depth value =
    let changed = ref false in
    let cell x =
      let v = Operands.force_operand st x in
      let result = visit depth v in
      if result == v then x
      else (
        changed := true;
        { Term.operand_raw = result })
    in
    let rec map mask n cells =
      match cells with
      | [] -> []
      | _ when mask = 0 -> cells
      | x :: rest when n > 0 ->
          let x = if mask land 1 = 0 then x else cell x in
          x :: map (mask asr 1) (n - 1) rest
      | _ -> raise Unsupported
    in
    let close (p : Term.binder) (c : Term.closure) =
      let slots =
        match (p.tactic, p.transport_levels) with
        | None, (Term.Unknown_levels | Term.Closed_levels _) ->
            Limits.closure_slots c.body
        | _ -> -1
      in
      map slots 512 c.env
    in
    match value with
    | Term.VLam (p, c) ->
        let env = close p c in
        if !changed then Term.VLam (p, { c with env }) else value
    | Term.VPi (p, domain, c) ->
        let input = visit depth domain in
        let env = close p c in
        if !changed || input != domain then Term.VPi (p, input, { c with env })
        else value
    | Term.VCon (id, fields) ->
        let fields = map (-1) 64 fields in
        if !changed then Term.VCon (id, fields) else value
    | Term.VDef (id, args)
    | Term.VBlocked (id, args, _)
    | Term.VCall (id, args, _)
      when id >= 0 ->
        let rec read n acc = function
          | [] -> acc
          | Term.EApp x :: xs when n > 0 ->
              read (n - 1) (Term.EApp (cell x) :: acc) xs
          | Term.EProj (i, p) :: xs when n > 0 ->
              read (n - 1) (Term.EProj (i, p) :: acc) xs
          | _ -> raise Unsupported
        in
        let args = read 64 [] args in
        if not !changed then value
        else
          let rec apply f = function
            | [] -> f
            | Term.EApp x :: xs ->
                apply (engine.apply st f (Operands.force_operand st x)) xs
            | Term.EProj (i, p) :: xs -> apply (engine.project st f i p) xs
          in
          let rec start acc = function
            | Term.EApp x :: xs -> start (Operands.force_operand st x :: acc) xs
            | rest -> apply (engine.apply_global st id (List.rev acc)) rest
          in
          Term.enter st;
          let result = start [] args in
          st.depth <- st.depth - 1;
          result
    | _ when Limits.component_fits engine st size value -> value
    | _ -> raise Unsupported
  in
  try Some (visit 0 system) with Unsupported -> None

(* A wall may expose its numeral only on its face, for example when
   glueU becomes the partial element there. Restrict each literal of a
   small join independently. Keep the composition coordinate fresh. *)
let literal_walls (engine : Operands.engine) st size face sides literal =
  match literal with
  | None -> false
  | Some expected when size > 0 && size < 256 ->
      let names = st.Term.faces.endpoints in
      let check slot endpoint =
        if slot < 0 || slot >= size || endpoint < 0 then false
        else
          match
            specialize ~limit:256 engine st slot
              (Term.VDef (endpoint, []))
              sides
          with
          | None -> false
          | Some value -> (
              let partial = engine.apply st value (Term.VRigid (size, [])) in
              match
                engine.force st
                  (engine.apply st partial (Term.VRigid (size + 1, [])))
              with
              | Term.VLit number -> Term.equal_literals expected number
              | _ -> false)
      in
      let rec visit depth v =
        Term.tick st;
        match engine.force st v with
        | Term.VRigid (slot, []) -> check slot names.one
        | v -> (
            match Eval_interval.interval_view st v with
            | Eval_interval.Interval_complement (Term.VRigid (slot, [])) ->
                check slot names.zero
            | Eval_interval.Interval_join (a, b) when depth > 0 ->
                visit (depth - 1) a && visit (depth - 1) b
            (* Constancy on one entire face suffices on its intersection. *)
            | Eval_interval.Interval_meet (a, b) when depth > 0 ->
                visit (depth - 1) a || visit (depth - 1) b
            | _ -> false)
      in
      visit 3 face
  | _ -> false

(* For an ordinary product the two fields are independent. Require
   the same constructor on the base and both faces, and a closed
   data type in each field so constant transport is the identity. *)
let product (engine : Operands.engine) st head params face sides base =
  let exception Unsupported in
  let require b = if not b then raise Unsupported in
  let endpoints = st.Term.faces.endpoints in
  try
    let left, right, slot, positive =
      let axis = function
        | Term.VRigid (k, []) -> (k, true)
        | x -> (
            match Eval_interval.interval_view st x with
            | Interval_complement (Term.VRigid (k, [])) -> (k, false)
            | _ -> raise Unsupported)
      in
      match Eval_interval.interval_view st face with
      | Interval_join (l, r) ->
          let k, p = axis l and j, q = axis r in
          require (k >= 0 && k = j && p <> q);
          (l, r, k, p)
      | _ -> raise Unsupported
    in
    let data = Term.datatype_info st head in
    require
      (Array.length data.constructors = 1
      && data.parameters >= 2 && data.parameters <= 8
      && List.compare_length_with params data.parameters = 0
      && List.for_all (function Term.EApp _ -> true | _ -> false) params);
    let ctor = data.constructors.(0) in
    let entry = Term.global st ctor in
    let info = Term.constructor_info st ctor in
    require
      ((not entry.sealed) && info.fields = 2
      && info.parameters = data.parameters);
    let args = Operands.arguments_of st params in
    let rec domains n = function
      | Term.Pi (_, _, body) when n > 0 -> domains (n - 1) body
      | Term.Pi (x, Term.Var i, Term.Pi (y, Term.Var j, target))
        when i < data.parameters && j > 0 && j <= data.parameters
             && not (x.erased || x.irrelevant || y.erased || y.irrelevant) ->
          let rec result k = function
            | Term.App (f, Term.Var m) when k < data.parameters && m = k + 2 ->
                result (k + 1) f
            | Term.Def h -> h = head && k = data.parameters
            | _ -> false
          in
          require (result 0 target);
          (i, j - 1)
      | _ -> raise Unsupported
    in
    let field index =
      let ty = engine.force st (List.nth args (data.parameters - index - 1)) in
      match ty with
      | Term.VDef (d, []) when d >= 0 && not (Term.global st d).sealed -> (
          match
            ((Term.global st d).definition, (Term.global st d).type_value)
          with
          | ( Term.Datatype
                {
                  record = false;
                  parameters = 0;
                  indices = 0;
                  defined = true;
                  _;
                },
              Term.VSort (Term.VUniverse l) ) ->
              (l, ty)
          | _ -> raise Unsupported)
      | _ -> raise Unsupported
    in
    let i, j = domains data.parameters entry.type_ in
    let first = field i and second = field j in
    let unpack value =
      match engine.force st value with
      | Term.VCon (c, [ b; a ]) when c = ctor ->
          (Operands.force_operand st a, Operands.force_operand st b)
      | _ -> raise Unsupported
    in
    let a, b = unpack base in
    let size = max (slot + 1) (Limits.rigid_bound engine st sides) in
    require (size < 512);
    let line =
      Eval_function.close_transport_line engine st size
        (Eval_function.abstract_line engine st size)
    in
    let wall high =
      let point =
        Term.VDef ((if high then endpoints.one else endpoints.zero), [])
      in
      let partial =
        match specialize engine st slot point sides with
        | Some v -> v
        | None -> raise Unsupported
      in
      let x, y =
        unpack
          (engine.apply st
             (engine.apply st partial (Term.VRigid (size, [])))
             (Term.VDef (Term.erased, [])))
      in
      (line x, line y)
    in
    let x0, y0 = wall positive and x1, y1 = wall (not positive) in
    let compose (l, ty) bottom s t =
      let b = Build.create () in
      let cap = Build.capture b in
      let k = cap l and carrier = cap ty and p = cap left and q = cap right in
      let u = cap s and v = cap t in
      let partial x = Build.lambda ~irrelevant:true "o" (fun _ -> x) in
      let walls =
        Build.lambda "i"
          (fun i ->
            Build.applied
              (Build.global st.faces.union)
              [ k; p; q; partial carrier; partial (u <@> i); partial (v <@> i) ])
          0
      in
      let sides = engine.eval st (Build.environment b) walls in
      {
        Term.operand_raw =
          engine.apply_global st st.faces.hcomp [ l; ty; face; sides; bottom ];
      }
    in
    Some (Term.VCon (ctor, [ compose second b y0 y1; compose first a x0 x1 ]))
  with Unsupported -> None

(* The captured operands of hcomp {ℓ} {R} {φ} u u₀. *)
type box = {
  level : Build.built;
  carrier : Build.built;
  phi : Build.built;
  u : Build.built;
  u0 : Build.built;
}

(* Project a homogeneous composition at a field of an eta record whose
   fields are a type parameter and, optionally, a family applied to the
   first field. Agda's [defineHCompForFields] composes each field over
   the record's own filler. A universe-valued field transports along a
   constant line of universes, which is the identity. *)
let rec project_composition (engine : Operands.engine) st id spine head
    parameters face sides base field projection =
  let stuck () = Term.VDef (id, Term.EProj (field, projection) :: spine) in
  let level =
    match spine with
    | [ _; _; _; _; Term.EApp level ] -> This (Operands.force_operand st level)
    | _ -> Null
  in
  let compose kit build =
    match (kit, level) with
    | This kit, This level ->
        let carrier = Term.VDef (head, parameters) in
        let b = Build.create () in
        let cap = Build.capture b in
        let r =
          {
            level = cap level;
            carrier = cap carrier;
            phi = cap face;
            u = cap sides;
            u0 = cap base;
          }
        in
        let term = build kit b r in
        engine.eval st (Build.environment b) (term 0)
    | _ -> stuck ()
  in
  let universe level arg =
    let wall =
      Term.VLam
        ( Term.explicit "i",
          {
            Term.env = [ { Term.operand_raw = sides } ];
            Term.body =
              Term.Lam
                ( { (Term.explicit "o") with Term.irrelevant = true },
                  Term.Proj
                    ( Term.App (Term.App (Term.Var 2, Term.Var 1), Term.Var 0),
                      field,
                      projection ) );
          } )
    in
    engine.apply_global st id
      [ level; arg; face; wall; engine.project st base field projection ]
  in
  let rec follow remaining type_ args =
    Term.tick st;
    match (engine.force st type_, args) with
    | Term.VPi (_, domain, c), arg :: rest -> (
        if remaining > 0 then
          follow (remaining - 1) (engine.instantiate st c arg) rest
        else
          match (engine.force st domain, engine.force st arg) with
          | Term.VSort (Term.VUniverse level), Term.VSort (Term.VUniverse _) ->
              universe level arg
          | Term.VSort (Term.VUniverse la), a ->
              compose (composition_kit st id) (fun kit b r ->
                  let la = Build.capture b la and a = Build.capture b a in
                  composed kit r ~field ~projection (fun _ -> la) (fun _ -> a))
          | _ -> stuck ())
    | _ -> stuck ()
  in
  match st.Term.globals.(head).Term.definition with
  | Term.Datatype info
    when info.Term.record && info.defined && info.eta
         && field < Array.length info.transport_parameters
         && info.projections.(field) = projection
         && List.compare_length_with parameters info.parameters = 0
         && List.for_all
              (function Term.EApp _ -> true | _ -> false)
              parameters -> (
      let args = Operands.arguments_of st parameters in
      match (info.transport_parameters.(field), info.transport_parameters) with
      | Term.Type_parameter pos, _ ->
          follow pos st.globals.(head).Term.type_value args
      | Term.Needs_filler, _ when field = 0 ->
          (* The first field may itself be declared [Set ℓ]. Read ℓ
             from the projection telescope, skipping the receiver. *)
          let rec direct type_ remaining =
            Term.tick st;
            match (type_, remaining) with
            | Term.Pi (_, _, body), _ :: rest -> direct body rest
            | Term.Pi (_, _, Term.Sort (Term.Universe (Term.Var i))), []
              when i > 0 && i <= info.parameters ->
                let level = List.nth args (info.parameters - i) in
                universe
                  (Eval_levels.level_successor engine st level)
                  (Term.VSort (Term.VUniverse level))
            | _ -> stuck ()
          in
          direct st.globals.(projection).Term.type_ args
      | ( Term.Family_parameter { position; _ },
          [| Term.Type_parameter _; Term.Family_parameter _ |] )
        when field = 1 -> (
          match
            family_level engine st st.globals.(head).type_value position args
          with
          | This lb ->
              let first = info.projections.(0) in
              compose (composition_kit st id) (fun kit b r ->
                  let lb = Build.capture b lb in
                  let family = Build.capture b (List.nth args position) in
                  let filler i =
                    let pair = filler kit r i in
                    fun depth -> Term.Proj (pair depth, 0, first)
                  in
                  composed kit r ~field ~projection
                    (fun _ -> lb)
                    (fun i -> family <@> filler i))
          | Null -> stuck ())
      | _ -> stuck ())
  | _ -> stuck ()

and composition_kit st id =
  let transport = st.Term.faces.transport in
  match st.globals.(id).Term.definition with
  | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
    when transport >= 0 && names.Term.negation >= 0 && names.endpoints.min >= 0
         && names.endpoints.max >= 0 && st.faces.union >= 0
         && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && (not st.globals.(transport).Term.sealed)
         && (not st.globals.(st.faces.union).Term.sealed)
         &&
         match st.globals.(transport).Term.definition with
         | Term.Primitive (Term.Kan (Term.Transport, other)) -> other = names
         | _ -> false ->
      This { hcomp = id; transport; union = st.faces.union; names }
  | _ -> Null

(* The family parameter has type A → Type ℓ. Read ℓ from it. *)
and family_level (engine : Operands.engine) st type_ remaining args =
  Term.tick st;
  match (engine.force st type_, args) with
  | Term.VPi (_, domain, _), _ :: _ when remaining = 0 -> (
      match engine.force st domain with
      | Term.VPi (_, _, codomain) -> (
          match
            engine.force st
              (engine.instantiate st codomain (Term.VDef (Term.erased, [])))
          with
          | Term.VSort (Term.VUniverse level) -> This level
          | _ -> Null)
      | _ -> Null)
  | Term.VPi (_, _, closure), arg :: rest ->
      family_level engine st
        (engine.instantiate st closure arg)
        (remaining - 1) rest
  | _ -> Null

(* hfillR i = hcomp (φ ∨ ~ i) (λ j → [φ ↦ u (i ∧ j), ~ i ↦ u₀]) u₀ *)
and filler kit r i =
  let global = Build.global and names = kit.names in
  let negated = global names.negation <@> i in
  Build.applied (global kit.hcomp)
    [
      r.level;
      r.carrier;
      Build.applied (global names.endpoints.max) [ r.phi; negated ];
      Build.lambda "j" (fun j ->
          Build.applied (global kit.union)
            [
              r.level;
              r.phi;
              negated;
              Build.lambda ~irrelevant:true "o" (fun _ -> r.carrier);
              r.u <@> Build.applied (global names.endpoints.min) [ i; j ];
              Build.lambda ~irrelevant:true "o" (fun _ -> r.u0);
            ]);
      r.u0;
    ]

(* comp (λ i → T i) φ (λ i o → u i o .f) (u₀ .f), as in Agda. *)
and composed kit r ~field ~projection level line =
  let global = Build.global and names = kit.names in
  let project (v : Build.built) : Build.built =
   fun depth -> Term.Proj (v depth, field, projection)
  in
  let max x y = Build.applied (global names.endpoints.max) [ x; y ] in
  let forward at x =
    Build.applied (global kit.transport)
      [
        Build.lambda "i" (fun i -> level (max i at));
        Build.lambda "i" (fun i -> line (max i at));
        at;
        x;
      ]
  in
  let one = global names.endpoints.one in
  Build.applied (global kit.hcomp)
    [
      level one;
      line one;
      r.phi;
      Build.lambda "i" (fun i ->
          Build.lambda ~irrelevant:true "o" (fun o ->
              forward i (project (r.u <@> i <@> o))));
      forward (global names.endpoints.zero) (project r.u0);
    ]
