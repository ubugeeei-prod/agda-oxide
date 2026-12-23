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

let composition_kit st id =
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
let rec family_level (engine : Operands.engine) st type_ remaining args =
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

(* The captured operands of hcomp {ℓ} {R} {φ} u u₀. *)
type box = {
  level : Build.built;
  carrier : Build.built;
  phi : Build.built;
  u : Build.built;
  u0 : Build.built;
}

(* hfillR i = hcomp (φ ∨ ~ i) (λ j → [φ ↦ u (i ∧ j), ~ i ↦ u₀]) u₀ *)
let filler kit r i =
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
let composed kit r ~field ~projection level line =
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

(* The projection [field] of [id] applied to [spine], a composition in the
   record [head]. *)
type projected = {
  id : int;
  spine : Term.spine;
  head : int;
  parameters : Term.spine;
  face : Term.value;
  sides : Term.value;
  base : Term.value;
  field : int;
  projection : int;
}

let stuck_projection p =
  Term.VDef (p.id, Term.EProj (p.field, p.projection) :: p.spine)

(* Compose the projected walls in the universe [level]. Transport along the
   constant line of universes [type_] is the identity. *)
let compose_types (engine : Operands.engine) st p level type_ =
  let wall =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = [ { Term.operand_raw = p.sides } ];
          Term.body =
            Term.Lam
              ( { (Term.explicit "o") with Term.irrelevant = true },
                Term.Proj
                  ( Term.App (Term.App (Term.Var 2, Term.Var 1), Term.Var 0),
                    p.field,
                    p.projection ) );
        } )
  in
  let base = engine.project st p.base p.field p.projection in
  engine.apply_global st p.id [ level; type_; p.face; wall; base ]

(* Transport the projected walls and base into the field's final type, then
   compose them there. [build] gives that type's level and line. *)
let compose_field (engine : Operands.engine) st p build =
  let level =
    match p.spine with
    | [ _; _; _; _; Term.EApp level ] -> This (Operands.force_operand st level)
    | _ -> Null
  in
  match (composition_kit st p.id, level) with
  | This kit, This level ->
      let b = Build.create () in
      let cap = Build.capture b in
      let r =
        {
          level = cap level;
          carrier = cap (Term.VDef (p.head, p.parameters));
          phi = cap p.face;
          u = cap p.sides;
          u0 = cap p.base;
        }
      in
      let #(level, line) = build kit b r in
      let term =
        composed kit r ~field:p.field ~projection:p.projection level line
      in
      engine.eval st (Build.environment b) (term 0)
  | _ -> stuck_projection p

(* A field typed by the parameter at [position]. *)
let rec compose_parameter (engine : Operands.engine) st p position type_ args =
  Term.tick st;
  match (engine.force st type_, args) with
  | Term.VPi (_, _, c), arg :: rest when position > 0 ->
      compose_parameter engine st p (position - 1)
        (engine.instantiate st c arg)
        rest
  | Term.VPi (_, domain, _), arg :: _ -> (
      match (engine.force st domain, engine.force st arg) with
      | Term.VSort (Term.VUniverse level), Term.VSort (Term.VUniverse _) ->
          compose_types engine st p level arg
      | Term.VSort (Term.VUniverse la), a ->
          compose_field engine st p (fun _ b _ ->
              let la = Build.capture b la and a = Build.capture b a in
              #((fun _ -> la), fun _ -> a))
      | _ -> stuck_projection p)
  | _ -> stuck_projection p

(* The first field may itself be declared [Set ℓ]. Read ℓ
   from the projection telescope, skipping the receiver. *)
let compose_first_type (engine : Operands.engine) st p (info : Term.datatype)
    args =
  let rec direct type_ remaining =
    Term.tick st;
    match (type_, remaining) with
    | Term.Pi (_, _, body), _ :: rest -> direct body rest
    | Term.Pi (_, _, Term.Sort (Term.Universe (Term.Var i))), []
      when i > 0 && i <= info.parameters ->
        let level = List.nth args (info.parameters - i) in
        compose_types engine st p
          (Eval_levels.level_successor engine st level)
          (Term.VSort (Term.VUniverse level))
    | _ -> stuck_projection p
  in
  direct st.Term.globals.(p.projection).Term.type_ args

(* A second field typed by the family at [position], applied to the first
   field. Compose it over the record's own filler. *)
let compose_family (engine : Operands.engine) st p (info : Term.datatype)
    position args =
  match
    family_level engine st st.Term.globals.(p.head).type_value position args
  with
  | Null -> stuck_projection p
  | This lb ->
      let first = info.projections.(0) in
      compose_field engine st p (fun kit b r ->
          let lb = Build.capture b lb in
          let family = Build.capture b (List.nth args position) in
          let filler i =
            let pair = filler kit r i in
            fun depth -> Term.Proj (pair depth, 0, first)
          in
          #((fun _ -> lb), fun i -> family <@> filler i))

(* Project a homogeneous composition at a field of an eta record whose
   fields are a type parameter and, optionally, a family applied to the
   first field. Agda's [defineHCompForFields] composes each field over
   the record's own filler. *)
let project_composition engine st id spine head parameters face sides base field
    projection =
  let p =
    { id; spine; head; parameters; face; sides; base; field; projection }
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
      | Term.Type_parameter position, _ ->
          compose_parameter engine st p position
            st.globals.(head).Term.type_value args
      | Term.Needs_filler, _ when field = 0 ->
          compose_first_type engine st p info args
      | ( Term.Family_parameter { position; _ },
          [| Term.Type_parameter _; Term.Family_parameter _ |] )
        when field = 1 ->
          compose_family engine st p info position args
      | _ -> stuck_projection p)
  | _ -> stuck_projection p
