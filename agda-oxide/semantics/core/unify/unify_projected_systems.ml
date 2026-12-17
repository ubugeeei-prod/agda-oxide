module Faces = Unify_faces
module Interval = Unify_interval
module Spines = Unify_spines
module Trials = Unify_trials

(* A system [primPOr i j u v] that is not applied to a proof: a partial
   element of [PartialP (i ∨ j) A]. *)
let rec partial_element st id spine =
  match spine with
  | [ _; _; _; _; _; _ ] -> (
      match (Term.global st id).Term.definition with
      | Term.Primitive (Term.Partial_union _) -> true
      | _ -> false)
  | _ -> false

(* Upstream compares partial elements only where their formula holds
   ([compareTermOnFace]). The formula of [primPOr i j u v] is [i ∨ j]. For
   every assignment of endpoints to variables that makes a conjunction of
   [i] or of [j] true, both sides must agree there. The system reduces to
   [u] or [v] when the assignment makes its face [i1]; a face that keeps an
   atom which is no variable leaves it stuck. Each side is applied to the
   canonical proof, which an irrelevant argument cannot inspect. A face that
   waits for a metavariable is compared once it is solved. *)
and unify_on_faces (engine : Spines.engine) st (mode @ local) level id spine
    other =
  let names =
    match (Term.global st id).Term.definition with
    | Term.Primitive (Term.Partial_union names) -> names
    | _ -> raise (Term.Internal "partial element")
  in
  let system = Term.VDef (id, spine) in
  match Eval.arguments_of st spine with
  | [ _; left_face; right_face; _; _; _ ] -> (
      match (face_maps st left_face, face_maps st right_face) with
      | Some left_maps, Some right_maps ->
          Faces.compare_faces st names level (left_maps @ right_maps) other
            system (fun _ left right -> engine.unify st mode level left right)
          [@nontail]
      | _ -> engine.postpone st mode level system other)
  | _ -> raise (Term.Internal "partial element")

(* The assignments of endpoints to variables that make an interval value
   [i1]: one for each conjunction of its normal form whose variables are
   consistent. As in upstream's [forallFaceMaps], an atom that is no
   variable stays an assumption of its conjunction and assigns nothing.
   [None] when an atom waits for a metavariable. *)
and face_maps st value =
  let form = Interval.interval_form st value in
  if
    List.exists
      (List.exists (fun (atom, _) -> Interval.interval_blocked st atom))
      form
  then None
  else
    Some
      (List.filter_map
         (fun clause -> Interval.face_assignment st Fun.id clause)
         form)

(* [value] with the variables of [map] replaced by their endpoints. *)
and substitute_faces st names level map value =
  match map with
  | [] -> value
  | _ -> (
      let read value =
        let env = Faces.face_environment names level map in
        Eval.eval st env (Eval.quote st level value)
      in
      let expensive = Faces.expensive_face st in
      (* A solve invalidates shared openings, but a projected union
         can still select its branch from the current operands. Allow
         this small check halfway through the initial 4,096-step delay
         or during a shorter retry delay. Keep short comparisons on
         ordinary readback and leave graph walks at the full threshold. *)
      let after_solve =
        st.scope.opening_at >= 0
        && st.scope.opening_at <> st.solved
        && st.fuel - 2048 <= st.scope.capture_after
      in
      if
        (not (expensive || after_solve))
        || st.operand_capture <> None || Eval.rewriting_active st
      then read value
      else
        match Faces.projected_face st names level map value with
        | This projected -> read projected
        | Null when not expensive -> read value
        | Null -> (
            let branch = Faces.face_branch st names level map value in
            match
              Faces.restrict_face_operand st ~nested:false names level map
                branch
            with
            | Some restricted -> restricted
            | None -> read branch))

(* Agda maps a split on a higher inductive type over composition.
   Require the last argument to be the scrutinee, with no refinement
   of indices, and the motive to be constant in that argument. *)
and split_target st entry prefix source base =
  let arity = List.length prefix in
  let rec split n = function
    | Term.Bind rest when n > 0 ->
        Term.tick st;
        split (n - 1) rest
    | Term.Bind (Term.Split { slot; data; branches; index_refinements = None })
      when n = 0 && data = source && slot = arity ->
        branches
    | _ -> raise Term.Mismatch
  in
  (match (entry.Term.definition, (Term.global st source).Term.definition) with
  | ( Term.Function { Term.tree = Some tree; _ },
      Term.Datatype
        {
          Term.defined = true;
          Term.record = false;
          Term.indices = 0;
          Term.constructors;
          _;
        } )
    when not (entry.sealed || (Term.global st source).Term.sealed) ->
      let branches = split arity tree in
      if not (Eval.has_path_branch st constructors branches 0) then
        raise Term.Mismatch
  | _ -> raise Term.Mismatch);
  match Spines.applied_type st entry prefix with
  | Term.VPi (_, Term.VDef (data, _), body)
    when data = source && not (Term.free_in 0 body.Term.body) ->
      Eval.force st (Eval.instantiate st body base)
  | _ -> raise Term.Mismatch

and map_sides st map sides =
  let ( <@> ) = Eval.Build.( <@> ) in
  let builder = Eval.Build.create () in
  let f = Eval.Build.capture builder map in
  let u = Eval.Build.capture builder sides in
  let term =
    Eval.Build.lambda "i"
      (fun i ->
        Eval.Build.lambda ~irrelevant:true "o" (fun o -> f <@> (u <@> i <@> o)))
      0
  in
  Eval.eval st (Eval.Build.environment builder) term

(* Compare the two images only after fixing the same function
   parameters, source carrier and extent. The target need not be
   a closed type when the same map is used on both sides. *)
and same_split_images (engine : Spines.engine) st (mode @ local) level fn left
    right =
  match (left, right) with
  | Term.EApp arg :: prefix, Term.EApp arg' :: args -> (
      let arg = Eval.force_operand st arg in
      let arg' = Eval.force_operand st arg' in
      match (Eval.force st arg, Eval.force st arg') with
      | ( Term.VDef
            ( op,
              [
                Term.EApp base;
                Term.EApp sides;
                Term.EApp face;
                Term.EApp ty;
                Term.EApp l;
              ] ),
          Term.VDef
            ( op',
              [
                Term.EApp other;
                Term.EApp walls;
                Term.EApp extent;
                Term.EApp carrier;
                Term.EApp u;
              ] ) )
        when op = op' && st.Term.faces.hcomp = op && st.operand_capture = None
             && not (Eval.rewriting_active st) -> (
          let base = Eval.force_operand st base in
          let sides = Eval.force_operand st sides in
          let face = Eval.force_operand st face in
          let ty = Eval.force_operand st ty in
          let l = Eval.force_operand st l in
          let other = Eval.force_operand st other in
          let walls = Eval.force_operand st walls in
          let extent = Eval.force_operand st extent in
          let carrier = Eval.force_operand st carrier in
          let u = Eval.force_operand st u in
          match (Term.global st op).Term.definition with
          | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)) -> (
              let compare () =
                let source =
                  match Eval.force st ty with
                  | Term.VDef (source, _) -> source
                  | _ -> raise Term.Mismatch
                in
                ignore (split_target st (Term.global st fn) prefix source base);
                engine.unify_spine st mode level prefix args;
                engine.unify st mode level l u;
                engine.unify st mode level ty carrier;
                engine.unify st mode level face extent;
                let map = Term.VDef (fn, prefix) in
                unify_composition_system engine st mode level
                  names.Term.endpoints face (map_sides st map sides)
                  (map_sides st map walls) (Eval.apply st map base)
                  (Eval.apply st map other)
              in
              match Trials.trial ~commit:true st compare with
              | Trials.Fits -> true
              | Trials.Different -> false
              | Trials.Waits ->
                  engine.postpone st mode level
                    (Term.VBlocked (fn, left, Term.rigid))
                    (Term.VBlocked (fn, right, Term.rigid));
                  true)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* For a constant motive Agda maps the split over the sides and
   base using primComp. For an eta record or a nonindexed datatype,
   reconstruct that clause only against its expanded hcomp. The
   transport of a point constructor can already have reduced. *)
and compare_split_comp (engine : Spines.engine) st (mode @ local) level fn
    prefix arg comp transport result =
  let entry = Term.global st fn in
  let names =
    match
      ( (Term.global st comp).Term.definition,
        (Term.global st transport).Term.definition )
    with
    | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
        Term.Primitive (Term.Kan (Term.Transport, other)) )
      when names = other ->
        names
    | _ -> raise Term.Mismatch
  in
  let source, face, sides, base =
    match Eval.observed st (Eval.force st arg) with
    | Term.VDef
        ( op,
          [
            Term.EApp base;
            Term.EApp sides;
            Term.EApp face;
            Term.EApp { Term.operand_raw = Term.VDef (source, _) };
            _;
          ] )
      when op = comp ->
        let base = Eval.force_operand st base in
        let sides = Eval.force_operand st sides in
        let face = Eval.force_operand st face in
        (source, face, sides, base)
    | _ -> raise Term.Mismatch
  in
  let target = split_target st entry prefix source base in
  let universe =
    match target with
    | Term.VDef (id, args)
      when (not (Term.global st id).Term.sealed)
           && (Term.eta_record st id
              ||
              match (Term.global st id).Term.definition with
              | Term.Datatype
                  {
                    Term.defined = true;
                    Term.indices = 0;
                    Term.record = false;
                    _;
                  } ->
                  true
              | _ -> false) -> (
        match Spines.applied_type st (Term.global st id) args with
        | Term.VSort (Term.VUniverse u) -> u
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch
  in
  let constant v =
    Term.VLam
      ( Term.explicit "i",
        { Term.env = [ { Term.operand_raw = v } ]; Term.body = Term.Var 1 } )
  in
  let map = Term.VDef (fn, prefix) in
  let mapped = map_sides st map sides in
  match
    Eval.heterogeneous_composition st ~transport ~composition:comp names
      (constant universe) (constant target) face mapped (Eval.apply st map base)
      []
  with
  | Term.VDef (id, rhs) when id = comp -> (
      match (result, rhs) with
      | ( Term.EApp base
          :: Term.EApp sides
          :: (Term.EApp face :: [ _; _ ] as prefix),
          Term.EApp other
          :: Term.EApp sides'
          :: (Term.EApp _ :: [ _; _ ] as prefix') ) ->
          let base = Eval.force_operand st base in
          let sides = Eval.force_operand st sides in
          let face = Eval.force_operand st face in
          let other = Eval.force_operand st other in
          let sides' = Eval.force_operand st sides' in
          engine.unify_spine st mode level prefix prefix';
          unify_composition_system engine st mode level names.Term.endpoints
            face sides sides' base other
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* Compare systems at a fresh interval restricted to their common face.
   Keep this rule for closed datatypes, paths and a local carrier with
   a variable, its boundary or two joined variables. A general extent can
   duplicate the surrounding environment at every face. *)
and unify_composition (engine : Spines.engine) st (mode @ local) level names
    left right =
  let local_carrier = function
    | Term.VRigid (x, []) -> x
    | Term.VFlex (meta, _) as pending when Term.meta_solved st meta -> (
        match Eval.force st pending with Term.VRigid (x, []) -> x | _ -> -1)
    | _ -> -1
  in
  let compare_on_face face face' carrier carrier' =
    match (carrier, carrier') with
    (* Projecting a pair after path transport can leave the projection
       outside the partial union. Only compare its two selected walls. *)
    | Term.VSort (Term.VUniverse _), Term.VSort (Term.VUniverse _) ->
        Interval.same_boundary st level face face'
    | Term.VDef (id, _), Term.VDef (id', _)
      when id = id' && id = st.Term.faces.path ->
        true
    | Term.VDef (id, []), Term.VDef (id', []) when id = id' -> (
        match (Term.global st id).Term.definition with
        | Term.Datatype info ->
            info.Term.defined && (not info.record) && info.parameters = 0
            && info.indices = 0
        | _ -> false)
    | _ -> (
        let x = local_carrier carrier in
        let valid i = i >= 0 && i < level && x <> i in
        x >= 0 && x < level
        && local_carrier carrier' = x
        &&
        match (face, face') with
        | Term.VRigid (i, []), Term.VRigid (j, []) -> i = j && valid i
        | _ -> (
            match
              ( Eval.interval_view st (Eval.force st face),
                Eval.interval_view st (Eval.force st face') )
            with
            | ( Eval.Interval_join (Term.VRigid (i, []), Term.VRigid (j, [])),
                Eval.Interval_join (Term.VRigid (k, []), Term.VRigid (l, [])) )
              ->
                valid i && valid j && ((i = k && j = l) || (i = l && j = k))
            | ( Eval.Interval_join (Term.VRigid (i, []), neg),
                Eval.Interval_join (neg', Term.VRigid (j, [])) )
            | ( Eval.Interval_join (neg, Term.VRigid (i, [])),
                Eval.Interval_join (Term.VRigid (j, []), neg') ) ->
                i = j && valid i
                && Interval.is_complement st i neg
                && Interval.is_complement st i neg'
            | _ -> false))
  in
  match (Eval.observed_spine st left, Eval.observed_spine st right) with
  | ( Term.EApp base
      :: Term.EApp sides
      :: (Term.EApp { Term.operand_raw = face }
          :: [ Term.EApp { Term.operand_raw = carrier }; _ ] as prefix),
      Term.EApp other
      :: Term.EApp sides'
      :: (Term.EApp { Term.operand_raw = face' }
          :: [ Term.EApp { Term.operand_raw = carrier' }; _ ] as prefix') )
    when compare_on_face face face' carrier carrier' ->
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let other = Eval.force_operand st other in
      let sides' = Eval.force_operand st sides' in
      engine.unify_spine st mode level prefix prefix';
      unify_composition_system engine st mode level names face sides sides' base
        other
  | _ -> engine.unify_spine st mode level left right

and unify_composition_system (engine : Spines.engine) st (mode @ local) level
    names face sides sides' base other =
  let flexible value =
    match Eval.force st value with Term.VFlex _ -> true | _ -> false
  in
  (match
     if flexible sides || flexible sides' then None else face_maps st face
   with
  | None -> engine.unify st mode level sides sides'
  | Some maps ->
      let at u = Eval.apply st u (Term.VRigid (level, [])) in
      Faces.compare_faces st names (level + 1) maps (at sides) (at sides')
        (fun _ a b -> engine.unify st mode (level + 1) a b));
  engine.unify st mode level base other

(* The carrier and face of Glue are ordinary arguments. The side type
   and equivalence are both partial elements over that same face. In
   particular a projection of a system can compute on each face even
   when the system itself is stuck at a generic point. *)
and unify_glue (engine : Spines.engine) st (mode @ local) level names left right
    =
  match (left, right) with
  | ( Term.EApp equiv
      :: Term.EApp side
      :: (Term.EApp face :: [ _; _; _ ] as prefix),
      Term.EApp equiv'
      :: Term.EApp side'
      :: (Term.EApp _ :: [ _; _; _ ] as prefix') ) -> (
      let equiv = Eval.force_operand st equiv in
      let side = Eval.force_operand st side in
      let face = Eval.force_operand st face in
      let equiv' = Eval.force_operand st equiv' in
      let side' = Eval.force_operand st side' in
      engine.unify_spine st mode level prefix prefix';
      (* A missing partial argument can be inferred as a whole. Applying
         it to an erased proof first would lose that pattern solution.
         Four lambdas are already rigid here. Keep inspecting their
         images in the original mode so a nested effect still requests
         replay, even on the last face. *)
      let flexible value =
        match Eval.force st value with Term.VFlex _ -> true | _ -> false
      in
      let whole =
        match (side, side', equiv, equiv') with
        | Term.VLam _, Term.VLam _, Term.VLam _, Term.VLam _ -> false
        | _ ->
            Spines.can_solve mode
            && (flexible side || flexible side' || flexible equiv
              || flexible equiv')
      in
      match if whole then None else face_maps st face with
      | None ->
          engine.unify st mode level side side';
          engine.unify st mode level equiv equiv'
      | Some maps ->
          let rec walk = function
            | [] -> ()
            | map :: rest ->
                let at value =
                  match Faces.glue_field st names level map value with
                  | This result -> result
                  | Null ->
                      Eval.apply st
                        (substitute_faces st names level map value)
                        (Term.VDef (Term.erased, []))
                in
                engine.unify st mode level (at side) (at side');
                engine.unify st mode level (at equiv) (at equiv');
                walk rest
          in
          walk maps [@nontail])
  | _ -> engine.unify_spine st mode level left right

(* Reconstructing a Glue element from its image is eta only when
   the given side agrees with that element on the whole extent. *)
and glue_eta (engine : Spines.engine) st (mode @ local) level id spine other =
  match spine with
  | Term.EApp image
    :: Term.EApp side
    :: (Term.EApp _ :: Term.EApp _ :: Term.EApp face :: [ _; _; _ ] as prefix)
    -> (
      let image = Eval.force_operand st image in
      let side = Eval.force_operand st side in
      let face = Eval.force_operand st face in
      match (Term.global st id).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue _, names)) -> (
          match Eval.force st image with
          | Term.VDef (head, Term.EApp element :: arguments)
            when let element = Eval.force_operand st element in
                 (match (Term.global st head).Term.definition with
                 | Term.Primitive (Term.Kan (Term.Unglue { glue; _ }, _)) ->
                     glue = id
                 | _ -> false)
                 && engine.same_spine st level prefix arguments
                 && engine.same st level element other -> (
              let element = Eval.force_operand st element in
              match face_maps st face with
              | None -> false
              | Some maps ->
                  List.for_all
                    (fun map ->
                      let at =
                        substitute_faces st names.Term.endpoints level map
                      in
                      engine.same st level
                        (Eval.apply st (at side) (Term.VDef (Term.erased, [])))
                        (at element))
                    maps)
          | Term.VDef (composition, _) -> (
              match other with
              | Term.VDef
                  ( transport,
                    [
                      Term.EApp base;
                      Term.EApp psi;
                      Term.EApp family;
                      Term.EApp _;
                    ] )
                when (Term.global st transport).Term.definition
                     = Term.Primitive (Term.Kan (Term.Transport, names))
                     && (Term.global st composition).Term.definition
                        = Term.Primitive
                            (Term.Kan (Term.Homogeneous_composition, names))
                -> (
                  let base = Eval.force_operand st base in
                  let psi = Eval.force_operand st psi in
                  let family = Eval.force_operand st family in
                  let commit = Spines.can_solve mode in
                  let mode = if commit then Spines.Solve else Spines.Read in
                  match
                    Trials.trial ~commit st (fun () ->
                        compare_glue_transport engine st mode level names
                          transport composition family psi base prefix side
                          image)
                  with
                  | Trials.Fits -> true
                  | Trials.Different -> false
                  | Trials.Waits ->
                      engine.postpone st mode level
                        (Term.VDef (id, spine))
                        other;
                      true)
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Agda's [doGlueKanOp] in eliminated position. When the uniform face
   is exactly the extent and the final face is its two endpoints, the
   partial fibre is total or empty on each final face. Compare the two
   compositions there without constructing an open fibre extension. *)
and compare_glue_transport (engine : Spines.engine) st (mode @ local) level
    names transport composition family psi base prefix side image =
  let endpoints = names.Term.endpoints in
  let zero = Term.VDef (endpoints.Term.zero, [])
  and one = Term.VDef (endpoints.one, []) in
  let fresh = Term.VRigid (level, []) in
  let proof = Term.VDef (Term.erased, []) in
  let check left right = engine.unify st Spines.Read level left right in
  let kit, la, lt, a, phi, t, e =
    match Eval.force st (Eval.apply st family fresh) with
    | Term.VDef
        ( head,
          [
            Term.EApp e;
            Term.EApp t;
            Term.EApp phi;
            Term.EApp a;
            Term.EApp lt;
            Term.EApp la;
          ] ) -> (
        let e = Eval.force_operand st e in
        let t = Eval.force_operand st t in
        let phi = Eval.force_operand st phi in
        let a = Eval.force_operand st a in
        let lt = Eval.force_operand st lt in
        let la = Eval.force_operand st la in
        match (Term.global st head).Term.definition with
        | Term.Primitive (Term.Kan (Term.Glue_type kit, _)) ->
            (kit, la, lt, a, phi, t, e)
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch
  in
  (match Eval.uniform_face st names level phi with
  | None -> raise Term.Mismatch
  | Some extent -> check extent psi);
  let at point value =
    substitute_faces st endpoints (level + 1) [ (level, point) ] value
  in
  check (at false phi) one;
  let boundary =
    Eval.apply_global st endpoints.max
      [ psi; Eval.apply_global st names.negation [ psi ] ]
  in
  check (at true phi) boundary;
  let target =
    List.map
      (fun v -> Term.EApp { Term.operand_raw = at true v })
      [ e; t; phi; a; lt; la ]
  in
  unify_glue engine st Spines.Read level endpoints prefix target;
  let hcomp value =
    match Eval.force st value with
    | Term.VDef
        ( id,
          [
            Term.EApp x;
            Term.EApp u;
            Term.EApp face;
            Term.EApp carrier;
            Term.EApp l;
          ] )
      when id = composition ->
        let x = Eval.force_operand st x in
        let u = Eval.force_operand st u in
        let face = Eval.force_operand st face in
        let carrier = Eval.force_operand st carrier in
        let l = Eval.force_operand st l in
        engine.unify st mode level l (at true la);
        check carrier (at true a);
        check face boundary;
        (u, x)
    | _ -> raise Term.Mismatch
  in
  let outer, inner = hcomp image in
  let system, start = hcomp inner in
  let env =
    List.init level (fun i ->
        { Term.operand_raw = Term.VRigid (level - i - 1, []) })
  in
  let forward r value =
    let line body =
      let family =
        Term.VLam
          ( Term.explicit "j",
            { Term.env; Term.body = Eval.quote st (level + 1) body } )
      in
      Term.VLam
        ( Term.explicit "j",
          {
            Term.env =
              [ { Term.operand_raw = family }; { Term.operand_raw = r } ];
            Term.body =
              Term.App
                ( Term.Var 1,
                  Term.App
                    (Term.App (Term.Def endpoints.max, Term.Var 0), Term.Var 2)
                );
          } )
    in
    Eval.apply_global st transport [ line la; line a; r; value ]
  in
  let initial =
    Eval.glue_image st kit.Term.equiv_fun (at false la) (at false lt)
      (at false a) (at false t) (at false e) base
  in
  check start (forward zero initial);
  let maps =
    match face_maps st boundary with
    | Some maps -> maps
    | None -> raise Term.Mismatch
  in
  List.iter
    (fun map ->
      let restrict = substitute_faces st endpoints (level + 1) map in
      let partial u = Eval.apply st (restrict u) proof in
      let wall u = Eval.apply st (Eval.apply st (restrict u) fresh) proof in
      let compare left right =
        engine.unify st Spines.Read (level + 1) left right
      in
      let result = restrict inner in
      match Eval.interval_endpoint st (Eval.force st (restrict psi)) with
      | Some Term.Interval_one ->
          let current =
            Eval.glue_image st kit.equiv_fun (restrict la) (restrict lt)
              (restrict a) (restrict t) (restrict e) (restrict base)
          in
          compare (wall system) (restrict (forward fresh current));
          compare (partial side) (restrict base);
          compare (wall outer) result
      | Some Term.Interval_zero ->
          compare (wall system) (restrict start);
          let final = partial (at true e) in
          let contract =
            Eval.project st (Eval.project st final 1 kit.snd) 0 kit.proof
          in
          let centre =
            Eval.project st (Eval.apply st contract result) 0 kit.centre
          in
          compare (partial side) (Eval.project st centre 0 kit.fst);
          compare (wall outer)
            (Eval.apply st (Eval.project st centre 1 kit.snd) fresh)
      | _ -> raise Term.Mismatch)
    maps
