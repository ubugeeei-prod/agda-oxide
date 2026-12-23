module Faces = Unify_faces
module Interval = Unify_interval
module Spines = Unify_spines
module Trials = Unify_trials

(* Read [value] with the assignments of [map], quoting it at [level]. *)
let substitute st names level map value =
  Faces.substitute st names level map value (Eval.quote st level)

(* The carrier and face of Glue are ordinary arguments. The side type
   and equivalence are both partial elements over that same face. In
   particular a projection of a system can compute on each face even
   when the system itself is stuck at a generic point. *)
let unify_glue (engine : Spines.engine) st (mode @ local) level names left right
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
      match if whole then None else Interval.face_maps st face with
      | None ->
          engine.unify st mode level side side';
          engine.unify st mode level equiv equiv'
      | Some maps ->
          let side = Faces.glue_operand st names level side
          and side' = Faces.glue_operand st names level side'
          and equiv = Faces.glue_operand st names level equiv
          and equiv' = Faces.glue_operand st names level equiv' in
          let rec walk = function
            | [] -> ()
            | map :: rest ->
                let more = rest <> [] in
                engine.unify st mode level (side ~more map) (side' ~more map);
                engine.unify st mode level (equiv ~more map) (equiv' ~more map);
                walk rest
          in
          walk maps [@nontail])
  | _ -> engine.unify_spine st mode level left right

(* The arguments of a Glue type, from its equivalences to the level of its
   carrier. *)
type glue_type = {
  kit : Term.glue_names;
  equivalences : Term.value;
  sides : Term.value;
  extent : Term.value;
  carrier : Term.value;
  side_level : Term.value;
  carrier_level : Term.value;
}

let read_glue_type st type_ =
  match Eval.force st type_ with
  | Term.VDef
      ( head,
        [
          Term.EApp equivalences;
          Term.EApp sides;
          Term.EApp extent;
          Term.EApp carrier;
          Term.EApp side_level;
          Term.EApp carrier_level;
        ] ) -> (
      let equivalences = Eval.force_operand st equivalences in
      let sides = Eval.force_operand st sides in
      let extent = Eval.force_operand st extent in
      let carrier = Eval.force_operand st carrier in
      let side_level = Eval.force_operand st side_level in
      let carrier_level = Eval.force_operand st carrier_level in
      match (Term.global st head).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue_type kit, _)) ->
          {
            kit;
            equivalences;
            sides;
            extent;
            carrier;
            side_level;
            carrier_level;
          }
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* The image of [value] in the carrier when each argument of the type is
   read through [at]. *)
let glue_image st (glue : glue_type) at value =
  Eval.glue_image st glue.kit.Term.equiv_fun (at glue.carrier_level)
    (at glue.side_level) (at glue.carrier) (at glue.sides)
    (at glue.equivalences) value

(* The transport of [value] along the carrier up to [stop]: at [j] the line
   is read at [max j stop]. [env] holds the variables below [level]. *)
let transport_carrier st (endpoints : Term.interval_names) transport env level
    glue stop value =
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
            [ { Term.operand_raw = family }; { Term.operand_raw = stop } ];
          Term.body =
            Term.App
              ( Term.Var 1,
                Term.App
                  (Term.App (Term.Def endpoints.max, Term.Var 0), Term.Var 2) );
        } )
  in
  Eval.apply_global st transport
    [ line glue.carrier_level; line glue.carrier; stop; value ]

(* The sides and the base of a composition whose carrier is the one of [glue]
   read through [at] and whose face is [boundary]. *)
let carrier_composition (engine : Spines.engine) st (mode @ local) level
    composition glue at boundary value =
  match Eval.force st value with
  | Term.VDef
      ( id,
        [
          Term.EApp base;
          Term.EApp sides;
          Term.EApp face;
          Term.EApp carrier;
          Term.EApp carrier_level;
        ] )
    when id = composition ->
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let face = Eval.force_operand st face in
      let carrier = Eval.force_operand st carrier in
      let carrier_level = Eval.force_operand st carrier_level in
      engine.unify st mode level carrier_level (at glue.carrier_level);
      engine.unify st Spines.Read level carrier (at glue.carrier);
      engine.unify st Spines.Read level face boundary;
      (sides, base)
  | _ -> raise Term.Mismatch

(* Agda's [doGlueKanOp] in eliminated position. When the uniform face
   is exactly the extent and the final face is its two endpoints, the
   partial fibre is total or empty on each final face. Compare the two
   compositions there without constructing an open fibre extension. *)
let compare_glue_transport (engine : Spines.engine) st (mode @ local) level
    (names : Term.kan_names) transport composition family psi base prefix side
    image =
  let endpoints = names.Term.endpoints in
  let zero = Term.VDef (endpoints.Term.zero, [])
  and one = Term.VDef (endpoints.one, []) in
  let fresh = Term.VRigid (level, []) in
  let proof = Term.VDef (Term.erased, []) in
  let check left right = engine.unify st Spines.Read level left right in
  let glue = read_glue_type st (Eval.apply st family fresh) in
  (match Eval.uniform_face st names level glue.extent with
  | None -> raise Term.Mismatch
  | Some extent -> check extent psi);
  let at point value =
    substitute st endpoints (level + 1) [ (level, point) ] value
  in
  check (at false glue.extent) one;
  let boundary =
    Eval.apply_global st endpoints.max
      [ psi; Eval.apply_global st names.negation [ psi ] ]
  in
  check (at true glue.extent) boundary;
  let target =
    List.map
      (fun v -> Term.EApp { Term.operand_raw = at true v })
      [
        glue.equivalences;
        glue.sides;
        glue.extent;
        glue.carrier;
        glue.side_level;
        glue.carrier_level;
      ]
  in
  unify_glue engine st Spines.Read level endpoints prefix target;
  let parts =
    carrier_composition engine st mode level composition glue (at true) boundary
  in
  let outer, inner = parts image in
  let system, start = parts inner in
  let env =
    List.init level (fun i ->
        { Term.operand_raw = Term.VRigid (level - i - 1, []) })
  in
  let forward stop value =
    transport_carrier st endpoints transport env level glue stop value
  in
  check start (forward zero (glue_image st glue (at false) base));
  let maps =
    match Interval.face_maps st boundary with
    | Some maps -> maps
    | None -> raise Term.Mismatch
  in
  List.iter
    (fun map ->
      let restrict = substitute st endpoints (level + 1) map in
      let partial u = Eval.apply st (restrict u) proof in
      let wall u = Eval.apply st (Eval.apply st (restrict u) fresh) proof in
      let compare left right =
        engine.unify st Spines.Read (level + 1) left right
      in
      let result = restrict inner in
      let total_fibre () =
        let current = glue_image st glue restrict (restrict base) in
        compare (wall system) (restrict (forward fresh current));
        compare (partial side) (restrict base);
        compare (wall outer) result
      in
      let empty_fibre () =
        compare (wall system) (restrict start);
        let kit = glue.kit in
        let final = partial (at true glue.equivalences) in
        let contract =
          Eval.project st (Eval.project st final 1 kit.snd) 0 kit.proof
        in
        let centre =
          Eval.project st (Eval.apply st contract result) 0 kit.centre
        in
        compare (partial side) (Eval.project st centre 0 kit.fst);
        compare (wall outer)
          (Eval.apply st (Eval.project st centre 1 kit.snd) fresh)
      in
      match Eval.interval_endpoint st (Eval.force st (restrict psi)) with
      | Some Term.Interval_one -> total_fibre ()
      | Some Term.Interval_zero -> empty_fibre ()
      | _ -> raise Term.Mismatch)
    maps

(* Compare a Glue element whose image is a composition with a transport
   along a line of Glue types. *)
let is_transport (engine : Spines.engine) st (mode @ local) level names
    composition prefix side image id spine other =
  match other with
  | Term.VDef
      ( transport,
        [ Term.EApp base; Term.EApp psi; Term.EApp family; Term.EApp _ ] )
    when (Term.global st transport).Term.definition
         = Term.Primitive (Term.Kan (Term.Transport, names))
         && (Term.global st composition).Term.definition
            = Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
    -> (
      let base = Eval.force_operand st base in
      let psi = Eval.force_operand st psi in
      let family = Eval.force_operand st family in
      let commit = Spines.can_solve mode in
      let mode = if commit then Spines.Solve else Spines.Read in
      match
        Trials.trial ~commit st (fun () ->
            compare_glue_transport engine st mode level names transport
              composition family psi base prefix side image)
      with
      | Trials.Fits -> true
      | Trials.Different -> false
      | Trials.Waits ->
          engine.postpone st mode level (Term.VDef (id, spine)) other;
          true)
  | _ -> false

let is_unglue st ~glue head =
  match (Term.global st head).Term.definition with
  | Term.Primitive (Term.Kan (Term.Unglue { glue = other; _ }, _)) ->
      other = glue
  | _ -> false

(* Whether [side] is [element] wherever [face] holds. *)
let agrees_on_extent (engine : Spines.engine) st level (names : Term.kan_names)
    face side element =
  match Interval.face_maps st face with
  | None -> false
  | Some maps ->
      List.for_all
        (fun map ->
          let at = substitute st names.endpoints level map in
          engine.same st level
            (Eval.apply st (at side) (Term.VDef (Term.erased, [])))
            (at element))
        maps

(* Reconstructing a Glue element from its image is eta only when
   the given side agrees with that element on the whole extent. *)
let glue_eta (engine : Spines.engine) st (mode @ local) level id spine other =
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
                 is_unglue st ~glue:id head
                 && engine.same_spine st level prefix arguments
                 && engine.same st level element other ->
              agrees_on_extent engine st level names face side
                (Eval.force_operand st element)
          | Term.VDef (composition, _) ->
              is_transport engine st mode level names composition prefix side
                image id spine other
          | _ -> false)
      | _ -> false)
  | _ -> false
