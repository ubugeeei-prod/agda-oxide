module Faces = Eval_faces
module Interval = Eval_interval
module Lines = Eval_lines
module Operands = Eval_operands
module Paths = Eval_paths
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* Agda's [doPathPKanOp] transports a dependent path by composing
   at the observed point j. Keep the original base on the transport
   face and follow the two endpoint lines on ~ j and j. *)
let transport_path (engine : Operands.engine) st id (names : Term.kan_names)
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

let is_transported_path engine st path =
  match Operands.force_operand st path with
  | Term.VDef (head, spine) ->
      head >= 0 && Interval.path_transport engine st head spine
  | _ -> false

(* A path projection can expose a composition of universes. Demand the
   transported point only when it supplies the type line. Ordinary
   projections keep the path's endpoints for conversion. *)
let project_transported_path (engine : Operands.engine) st size face line =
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
