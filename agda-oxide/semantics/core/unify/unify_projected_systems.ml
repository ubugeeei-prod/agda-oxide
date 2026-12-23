module Faces = Unify_faces
module Interval = Unify_interval
module Spines = Unify_spines
module Trials = Unify_trials

let face_maps = Interval.face_maps
let substitute_faces = Unify_glue.substitute

let unify_glue, glue_eta, compare_glue_transport =
  Unify_glue.(unify_glue, glue_eta, compare_glue_transport)

(* A system [primPOr i j u v] that is not applied to a proof: a partial
   element of [PartialP (i ∨ j) A]. *)
let partial_element st id spine =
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
let unify_on_faces (engine : Spines.engine) st (mode @ local) level id spine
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

let[@inline] force_box st base sides face carrier level =
  let base = Eval.force_operand st base in
  let sides = Eval.force_operand st sides in
  let face = Eval.force_operand st face in
  let carrier = Eval.force_operand st carrier in
  let level = Eval.force_operand st level in
  #(base, sides, face, carrier, level)

let unify_composition_system (engine : Spines.engine) st (mode @ local) level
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

let compare_split_comp (engine : Spines.engine) st (mode @ local) level fn
    prefix arg comp transport result =
  let #(names, rhs) =
    Unify_split.composition st level fn prefix arg comp transport
  in
  match (result, rhs) with
  | ( Term.EApp base :: Term.EApp sides :: (Term.EApp face :: [ _; _ ] as prefix),
      Term.EApp other
      :: Term.EApp sides'
      :: (Term.EApp _ :: [ _; _ ] as prefix') ) ->
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let face = Eval.force_operand st face in
      let other = Eval.force_operand st other in
      let sides' = Eval.force_operand st sides' in
      engine.unify_spine st mode level prefix prefix';
      unify_composition_system engine st mode level names face sides sides' base
        other
  | _ -> raise Term.Mismatch

(* Compare the two images only after fixing the same function
   parameters, source carrier and extent. The target need not be
   a closed type when the same map is used on both sides. *)
let same_split_images (engine : Spines.engine) st (mode @ local) level fn left
    right =
  match (left, right) with
  | Term.EApp arg :: prefix, Term.EApp arg' :: args -> (
      let arg = Eval.force_operand st arg in
      let arg' = Eval.force_operand st arg' in
      match (Eval.force st arg, Eval.force st arg') with
      | (Term.VCon _, Term.VDef (op, _) | Term.VDef (op, _), Term.VCon _)
        when op = st.Term.faces.hcomp && st.faces.transport >= 0
             && st.operand_capture = None
             && not (Eval.rewriting_active st) ->
          (* A function-valued recursor at a point and a direct recursor
             can have different motives. Compare their computed images. *)
          Trials.trial ~commit:true st (fun () ->
              let #(_, result) =
                Unify_split.composition st level fn prefix arg op
                  st.faces.transport
              in
              compare_split_comp engine st mode level fn args arg' op
                st.faces.transport result)
          = Trials.Fits
      | ( Term.VDef
            ( op,
              [
                Term.EApp base;
                Term.EApp sides;
                Term.EApp face;
                Term.EApp carrier;
                Term.EApp universe;
              ] ),
          Term.VDef
            ( op',
              [
                Term.EApp base';
                Term.EApp sides';
                Term.EApp face';
                Term.EApp carrier';
                Term.EApp universe';
              ] ) )
        when op = op' && st.Term.faces.hcomp = op && st.operand_capture = None
             && not (Eval.rewriting_active st) -> (
          let #(base, sides, face, carrier, universe) =
            force_box st base sides face carrier universe
          in
          let #(base', sides', face', carrier', universe') =
            force_box st base' sides' face' carrier' universe'
          in
          match (Term.global st op).Term.definition with
          | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)) -> (
              let compare () =
                let source =
                  match Eval.force st carrier with
                  | Term.VDef (source, _) -> source
                  | _ -> raise Term.Mismatch
                in
                ignore
                  (Unify_split.split_target st level (Term.global st fn) prefix
                     source base);
                engine.unify_spine st mode level prefix args;
                engine.unify st mode level universe universe';
                engine.unify st mode level carrier carrier';
                engine.unify st mode level face face';
                let map = Term.VDef (fn, prefix) in
                unify_composition_system engine st mode level
                  names.Term.endpoints face
                  (Unify_split.map_sides st map sides)
                  (Unify_split.map_sides st map sides')
                  (Eval.apply st map base) (Eval.apply st map base')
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

(* The variable that a carrier is, or -1. *)
let local_carrier st = function
  | Term.VRigid (x, []) -> x
  | Term.VFlex (meta, _) as pending when Term.meta_solved st meta -> (
      match Eval.force st pending with Term.VRigid (x, []) -> x | _ -> -1)
  | _ -> -1

let closed_datatype st id =
  match (Term.global st id).Term.definition with
  | Term.Datatype info ->
      info.Term.defined && (not info.record) && info.parameters = 0
      && info.indices = 0
  | _ -> false

(* Whether two faces are one variable, its boundary or a join of two
   variables, in either order. The variables are bound below [level] and
   are not the carrier [x]. *)
let same_local_face st level x face face' =
  let valid i = i >= 0 && i < level && x <> i in
  match (face, face') with
  | Term.VRigid (i, []), Term.VRigid (j, []) -> i = j && valid i
  | _ -> (
      match
        ( Eval.interval_view st (Eval.force st face),
          Eval.interval_view st (Eval.force st face') )
      with
      | ( Eval.Interval_join (Term.VRigid (i, []), Term.VRigid (j, [])),
          Eval.Interval_join (Term.VRigid (k, []), Term.VRigid (l, [])) ) ->
          valid i && valid j && ((i = k && j = l) || (i = l && j = k))
      | ( Eval.Interval_join (Term.VRigid (i, []), neg),
          Eval.Interval_join (neg', Term.VRigid (j, [])) )
      | ( Eval.Interval_join (neg, Term.VRigid (i, [])),
          Eval.Interval_join (Term.VRigid (j, []), neg') ) ->
          i = j && valid i
          && Interval.is_complement st i neg
          && Interval.is_complement st i neg'
      | _ -> false)

let compares_on_face st level face face' carrier carrier' =
  match (carrier, carrier') with
  (* Projecting a pair after path transport can leave the projection
     outside the partial union. Only compare its two selected walls. *)
  | Term.VSort (Term.VUniverse _), Term.VSort (Term.VUniverse _) ->
      Interval.same_boundary st level face face'
  | Term.VDef (id, _), Term.VDef (id', _)
    when id = id' && id = st.Term.faces.path ->
      true
  | Term.VDef (id, []), Term.VDef (id', []) when id = id' ->
      closed_datatype st id
  | _ ->
      let x = local_carrier st carrier in
      x >= 0 && x < level
      && local_carrier st carrier' = x
      && same_local_face st level x face face'

(* Compare systems at a fresh interval restricted to their common face.
   Keep this rule for closed datatypes, paths and a local carrier with
   a variable, its boundary or two joined variables. A general extent can
   duplicate the surrounding environment at every face. *)
let unify_composition (engine : Spines.engine) st (mode @ local) level names
    left right =
  match (Eval.observed_spine st left, Eval.observed_spine st right) with
  | ( Term.EApp base
      :: Term.EApp sides
      :: (Term.EApp { Term.operand_raw = face }
          :: [ Term.EApp { Term.operand_raw = carrier }; _ ] as prefix),
      Term.EApp other
      :: Term.EApp sides'
      :: (Term.EApp { Term.operand_raw = face' }
          :: [ Term.EApp { Term.operand_raw = carrier' }; _ ] as prefix') )
    when compares_on_face st level face face' carrier carrier' ->
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let other = Eval.force_operand st other in
      let sides' = Eval.force_operand st sides' in
      engine.unify_spine st mode level prefix prefix';
      (* Two copies of a nested box may share no numeral cells. Compare
         both complete graphs before restricting the sides to the face.
         A miss leaves the ordinary comparison and its solving order intact. *)
      let same_box =
        match carrier with
        | Term.VDef (_, []) ->
            st.call_inference = Term.Unique
            && Eval.can_reuse_opening st
            && Spines.matching_equations st 4096 sides base sides' other
        | _ -> false
      in
      if not same_box then
        unify_composition_system engine st mode level names face sides sides'
          base other
  | _ -> engine.unify_spine st mode level left right
