module Operands = Eval_operands
module Build = Operands.Build

let ( <@> ) = Build.( <@> )

type kit = { hcomp : int; transport : int; union : int; names : Term.kan_names }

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
