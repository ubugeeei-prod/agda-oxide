(* A saturated path application or partial union can select its result
   before readback when the map directly fixes its deciding variable.
   In particular a right face alone cannot override a true left face. *)
let face_branch st names level map value =
  let endpoint id expected =
    id >= 0 && id < st.Term.global_count
    && Eval.interval_endpoint st (Term.VDef (id, [])) = Some expected
  in
  let select variable zero one =
    if variable < 0 || variable >= level then value
    else
      match List.assoc_opt variable map with
      | Some true when endpoint names.Term.one Term.Interval_one ->
          Term.tick st;
          one
      | Some false when endpoint names.zero Term.Interval_zero ->
          Term.tick st;
          zero
      | _ -> value
  in
  match value with
  | Term.VDef (id, spine) when id >= 0 && id < st.global_count -> (
      match (st.globals.(id).Term.definition, Eval.observed_spine st spine) with
      | ( Term.Primitive Term.Path_apply,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (variable, []) };
            Term.EApp _;
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
          ] ) ->
          let right = Eval.force_operand st right in
          let left = Eval.force_operand st left in
          select variable left right
      | ( Term.Primitive (Term.Partial_union _),
          [
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VRigid (variable, []) };
            Term.EApp _;
          ] ) ->
          let right = Eval.force_operand st right in
          let left = Eval.force_operand st left in
          select variable right left
      | ( Term.Primitive (Term.Partial_union _),
          [
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VDef (neg, negated) };
            Term.EApp _;
          ] )
        when neg >= 0 && neg < st.global_count
             &&
             match st.globals.(neg).Term.definition with
             | Term.Primitive (Term.Interval_negation ep) -> ep = names
             | _ -> false -> (
          match Eval.observed_spine st negated with
          | [ Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } ] ->
              let right = Eval.force_operand st right in
              let left = Eval.force_operand st left in
              select variable left right
          | _ -> value)
      | _ -> value)
  | _ -> value

(* A projected partial element can close over an entire binary system.
   Select the branch before quoting its field. Like [Eval.partial_union],
   pass canonical evidence even when the chosen function stays neutral.
   Its result can still depend on the point being substituted.
   Only the conversion scope needs to be active. Even after a solve,
   [face_branch] decides from the current operands and map. It neither
   reads an earlier opening nor makes one available for reuse. *)
let projected_face st names level map value =
  match (map, value) with
  | ( [ _ ],
      Term.VLam
        ( binder,
          {
            Term.env = system :: _;
            body =
              Term.Proj
                ( Term.App (Term.Var 1, Term.App (Term.Def proof, Term.Var 0)),
                  field,
                  projection );
          } ) )
    when proof = Term.erased
         && st.Term.call_inference = Term.Unique
         && st.scope.opening_at >= 0
         && (not st.scope.reading_line)
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match Eval.force_operand st system with
      | Term.VDef (id, _) as system
        when id = st.faces.union && id >= 0 && id < st.global_count -> (
          let head = st.globals.(id) in
          match head.definition with
          | Term.Primitive (Term.Partial_union kit)
            when (not head.sealed) && kit = names ->
              let branch = face_branch st names level map system in
              if branch == system then Null
              else
                let call = Term.App (Term.Var 1, Term.Def Term.erased) in
                let body = Term.Proj (call, field, projection) in
                This
                  (Term.VLam
                     ( binder,
                       { Term.env = [ { Term.operand_raw = branch } ]; body } ))
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* In a short conversion, constructing the scope proof can cost more
   than quoting the operand. Wait 8,192 further steps after the capture
   threshold and retain the ordinary path outside conversion scopes. *)
let expensive_face st =
  st.Term.scope.opening_at >= 0 && st.fuel <= st.scope.capture_after - 8192

(* A quoted Glue side can expose the entire split as syntax. A literal
   pair needs only the field under observation. Keep this rule local to
   checked, visible record constructors and their declared projections. *)
let pair_component st field projection = function
  | Term.Lam (_, Term.App (Term.App (Term.Con mk, first), second))
    when (field = 0 || field = 1)
         && mk >= 0 && mk < st.Term.global_count && mk <> st.nat_suc
         && not st.globals.(mk).sealed -> (
      match st.globals.(mk).definition with
      | Term.Constructor { Term.datatype; fields = 2; _ } -> (
          let owner = Term.global st datatype in
          match owner.definition with
          | Term.Datatype info
            when (not owner.sealed) && info.record && info.defined
                 && Array.length info.projections = 2
                 && info.projections.(field) = projection
                 && not (Term.irrelevant_field info field) ->
              This (if field = 0 then first else second)
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* The first capture is i. Check the exact (~ i, i) prefix and the
   interval kit before choosing a branch at the assigned endpoint. *)
let complementary_faces st names = function
  | Term.App
      ( Term.App
          ( Term.App (Term.Def union, Term.Def level),
            Term.App (Term.Def neg, Term.Var 1) ),
        Term.Var 1 )
    when level = Term.erased
         && union = st.Term.faces.union
         && union >= 0 && union < st.global_count && neg >= 0
         && neg < st.global_count -> (
      let head = st.globals.(union) and inverse = st.globals.(neg) in
      (not (head.sealed || inverse.sealed))
      &&
      match (head.definition, inverse.definition) with
      | ( Term.Primitive (Term.Partial_union u),
          Term.Primitive (Term.Interval_negation n) ) ->
          u = names && n = names && names.zero >= 0
          && names.zero < st.global_count
          && names.one >= 0
          && names.one < st.global_count
          && st.globals.(names.zero).definition
             = Term.Primitive Term.Interval_zero
          && st.globals.(names.one).definition
             = Term.Primitive Term.Interval_one
      | _ -> false)
  | _ -> false

(* Slot zero will be replaced. Mark any other slot that might contain
   the assigned variable. Only inspect the selected syntax when at
   least one such slot exists. A mask overflow keeps the ordinary walk.
   Return the number of cells to charge, or zero on a miss. The cells are
   observed. *)
let rec face_slots variable term index uncertain = function
  | [] ->
      if uncertain = 0 || Eval.term_slots 2 term land uncertain = 0 then index
      else 0
  | _ when index >= 48 || index >= Sys.int_size - 1 -> 0
  | { Term.operand_raw = Term.VRigid (i, []) } :: tail when i <> variable ->
      face_slots variable term (index + 1) uncertain tail
  | { Term.operand_raw = Term.VDef (_, []) } :: tail ->
      face_slots variable term (index + 1) uncertain tail
  | _ :: tail ->
      face_slots variable term (index + 1) (uncertain lor (1 lsl index)) tail

let glue_field st names level map value =
  match (map, value) with
  | ( [ (variable, point) ],
      Term.VLam
        ( _,
          {
            Term.env = cell :: tail;
            body =
              Term.Proj
                ( Term.App
                    ( Term.App (Term.App (Term.App (faces, _), left), right),
                      Term.Def proof ),
                  field,
                  projection );
          } ) )
    when (match Eval.force_operand st cell with
         | Term.VRigid (k, []) -> k = variable && k >= 0 && k < level
         | _ -> false)
         && proof = Term.erased
         && st.Term.call_inference = Term.Unique
         && expensive_face st && Eval.can_reuse_opening st
         && complementary_faces st names faces -> (
      match
        pair_component st field projection (if point then right else left)
      with
      | Null -> Null
      | This term ->
          let cells =
            face_slots variable term 1 0 (Eval.observed_fields st tail)
          in
          if cells = 0 then Null
          else (
            Term.charge st (cells + 1);
            let endpoint =
              Term.VDef ((if point then names.one else names.zero), [])
            in
            let evidence = Term.VDef (Term.erased, []) in
            (* The branch proof and the outer proof precede the captures. *)
            This
              (Eval.eval st
                 ({ Term.operand_raw = evidence }
                 :: { Term.operand_raw = evidence }
                 :: { Term.operand_raw = endpoint }
                 :: tail)
                 term)))
  | _ -> Null
