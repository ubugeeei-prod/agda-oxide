module Function = Eval_function
module Interval = Eval_interval
module Operands = Eval_operands
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

type system = Universe | Glue of Term.glue_names * Term.value * Term.value

(* Adjacent transports share a coordinate. The inner Glue transport
   may also start at empty extent.
   Inspect only the immediate source, leaving arbitrary nested Glue
   computations neutral until their constructor is available. *)
let adjacent ?(empty_inner = false) ?engine st id extent base eliminate =
  let expose value =
    match engine with
    | None -> value
    | Some (e : Operands.engine) -> e.force st value
  in
  let slot = function
    | Term.VRigid (k, []) -> k
    | v -> (
        match Interval.interval_view st v with
        | Interval_complement (Term.VRigid (k, [])) -> k
        | _ -> -1)
  in
  let point = function Term.VCon _ | Term.VLit _ -> true | _ -> false in
  let k = slot (expose extent) in
  k >= 0
  &&
  if eliminate then point (expose base)
  else
    match expose base with
    | Term.VDef (h, [ Term.EApp v; Term.EApp r; _; _ ]) when h = id ->
        let inner = expose (Operands.force_operand st r) in
        (slot inner = k
        || empty_inner
           && Interval.interval_endpoint st inner = Some Term.Interval_zero)
        && point (expose (Operands.force_operand st v))
    | _ -> false

(* A transport that these rules cannot compute stays neutral. *)
exception Unsupported

let require condition = if not condition then raise Unsupported
let supported = function Some value -> value | None -> raise Unsupported

let starts_empty st extent =
  Interval.interval_endpoint st extent = Some Term.Interval_zero

let literal_coordinate st = function
  | Term.VRigid (_, []) -> true
  | value -> (
      match Interval.interval_view st value with
      | Interval_complement (Term.VRigid (_, [])) -> true
      | _ -> false)

(* A visible datatype without parameters or indices. *)
let constant_data (engine : Operands.engine) st carrier =
  match engine.force st carrier with
  | Term.VDef (head, []) when head >= 0 && not st.Term.globals.(head).sealed
    -> (
      match st.globals.(head).definition with
      | Term.Datatype data ->
          data.defined && (not data.record) && data.parameters = 0
          && data.indices = 0
      | _ -> false)
  | _ -> false

(* Keep dependent base families neutral. Reopening their
   fillers here can expand a hierarchy of transported proofs. *)
let closed_data (engine : Operands.engine) st size carrier =
  match engine.force st carrier with
  | Term.VDef (head, arguments)
    when head >= 0 && not st.Term.globals.(head).sealed -> (
      match st.globals.(head).definition with
      | Term.Datatype data ->
          data.defined && (not data.record) && data.indices = 0
          && data.parameters <= 8
          && List.compare_length_with arguments data.parameters = 0
          && Eval_limits.rigid_bound engine st carrier <= size
      | _ -> false)
  | _ -> false

(* Unglue constant data over a union of two literal faces. The face can
   move while the base stays fixed. *)
let stationary_base (engine : Operands.engine) st size ~system ~eliminate face
    carrier extent =
  eliminate
  && (match system with Glue _ -> true | Universe -> false)
  && starts_empty st extent
  && constant_data engine st carrier
  && (match Interval.interval_view st face with
     | Interval_join (left, right) ->
         literal_coordinate st left && literal_coordinate st right
     | _ -> false)
  && Eval_limits.rigid_bound engine st face <= size

(* [base] is itself a transport from a constructor. *)
let nested_transport st id value extent =
  adjacent st id
    (Operands.force_operand st extent)
    (Operands.force_operand st value)
    true

let computes_universe (engine : Operands.engine) st id ~eliminate carrier extent
    base =
  eliminate
  || Interval.adjacent_transport engine st id extent base
  || (match engine.force st carrier with
     | Term.VDef (_, [ _; _; _; Term.EApp source; _; _ ]) as domain
       when Function.glue_domain st domain
            && constant_data engine st (Operands.force_operand st source) -> (
         adjacent st id extent base false
         ||
         match engine.force st base with
         | Term.VDef (op, [ _; _; _; _; _ ]) ->
             literal_coordinate st extent && op = st.Term.faces.hcomp
         | Term.VDef (head, [ Term.EApp value; Term.EApp inner; _; _ ])
           when head = id ->
             starts_empty st extent && nested_transport st id value inner
         | _ -> false)
     | _ -> false)
  || constant_data engine st carrier
     && (literal_coordinate st extent
        ||
        match engine.force st base with
        | Term.VDef (op, [ _; _; _; _; _ ]) -> op = st.Term.faces.hcomp
        | _ -> false)

let computes_glue (engine : Operands.engine) st id ~eliminate ~stationary
    carrier extent base =
  adjacent ~engine ~empty_inner:true st id extent base eliminate
  || stationary
  || starts_empty st extent
     &&
     match engine.force st base with
     | Term.VCon _ | Term.VLit _ -> eliminate
     | Term.VDef (op, [ _; _; _; _; _ ]) -> op = st.Term.faces.hcomp
     | Term.VDef (head, [ Term.EApp value; Term.EApp inner; _; _ ])
       when head = id && constant_data engine st carrier ->
         nested_transport st id value inner
     | _ -> false

(* Interval operations on terms under construction. *)
let negate (names : Term.kan_names) i = Build.global names.negation <@> i

let join (names : Term.kan_names) i j =
  Build.global names.endpoints.max <@> i <@> j

let meet (names : Term.kan_names) i j =
  Build.global names.endpoints.min <@> i <@> j

let union st level carrier left right on_left on_right =
  let partial value = Build.lambda ~irrelevant:true "o" (fun _ -> value) in
  Build.applied
    (Build.global st.Term.faces.union)
    [ level; left; right; partial carrier; partial on_left; partial on_right ]

(* The transported Glue type or universe, with its captured operands.
   [level], [carrier], [face] and [sides] vary over the line. [uniform]
   is the part of the face that holds everywhere on it. *)
type line = {
  level : Build.built;
  carrier : Build.built;
  sides : Build.built;
  uniform : Build.built;
  face : Build.built;
  extent : Build.built;
  base : Build.built;
  zero : Build.built;
  one : Build.built;
  proof : Build.built;
}

(* What distinguishes the two systems. [side] is the level and type glued
   at a coordinate, and [back] maps its elements to the base. [fibre]
   extends the partial fibre over [target] given by the end of the
   filler. *)
type fibration = {
  unglue : Build.built -> Build.built;
  side : Build.built -> Build.built * Build.built;
  back : Build.built -> Build.built -> Build.built;
  fibre : target:Build.built -> filled:Build.built -> Build.built;
}

let move id level family extent value =
  Build.applied (Build.global id)
    [ Build.lambda "j" level; Build.lambda "j" family; extent; value ]

(* A side of a universe composition is a line of types. Transport along
   the reversed line is its map to the base. *)
let universe_fibration st id names (kit : Term.universe_kit) line =
  let level i = line.level <@> i in
  let side_at i j = line.sides <@> i <@> j <@> line.proof in
  let sub_in level carrier extent value =
    Build.applied (Build.global kit.sub_in) [ level; carrier; extent; value ]
  in
  let unglue i =
    let level = level i in
    let universe depth = Term.Sort (Term.Universe (level depth)) in
    let source =
      sub_in
        (Build.global Term.level_suc <@> level)
        universe (line.face <@> i) (line.carrier <@> i)
    in
    Build.applied
      (Build.global kit.unglue_u)
      [ level; line.face <@> i; line.sides <@> i; source; line.base ]
  in
  let back i value =
    move id
      (fun _ -> level i)
      (fun j -> side_at i (negate names j))
      line.zero value
  in
  let fibre ~target ~filled =
    let last = level line.one in
    let extent = join names line.extent line.uniform in
    let point =
      union st last
        (side_at line.one line.one)
        line.extent line.uniform line.base filled
    in
    Build.applied (Build.global kit.witness)
      [
        last;
        Build.lambda "i" (fun i -> side_at line.one (negate names i));
        extent;
        point;
        sub_in last (line.carrier <@> line.one) extent target;
      ]
  in
  { unglue; side = (fun i -> (level i, side_at i line.one)); back; fibre }

(* A side of a Glue type is the domain of an equivalence with the base. *)
let glue_fibration st names (glue : Term.glue_names)
    (extension : Term.glue_extension) line ~side_level ~equivalence =
  let level i = line.level <@> i and carrier i = line.carrier <@> i in
  let side i = line.sides <@> i <@> line.proof in
  let unglue i =
    Build.applied
      (Build.global extension.unglue)
      [
        level i;
        side_level <@> i;
        carrier i;
        line.face <@> i;
        line.sides <@> i;
        equivalence <@> i;
        line.base;
      ]
  in
  let back i value =
    Build.applied
      (Build.global glue.equiv_fun)
      [
        side_level <@> i;
        level i;
        side i;
        carrier i;
        equivalence <@> i <@> line.proof;
        value;
      ]
  in
  let fibre ~target ~filled =
    let domain_level = side_level <@> line.one and domain = side line.one in
    let last = level line.one and codomain = carrier line.one in
    let max_level = Build.global Term.level_max <@> domain_level <@> last in
    let path_to_target value =
      Build.applied
        (Build.global st.Term.faces.path)
        [
          last;
          Build.lambda "i" (fun _ -> codomain);
          back line.one value;
          target;
        ]
    in
    let fibre_type =
      Build.applied
        (Build.global extension.sigma)
        [ domain_level; last; domain; Build.lambda "y" path_to_target ]
    in
    let constant_fibre value =
      Build.applied
        (fun _ -> Term.Con extension.pair)
        [ value; Build.lambda "i" (fun _ -> target) ]
    in
    let extent = join names line.extent line.uniform in
    let partial =
      union st max_level fibre_type line.extent line.uniform
        (constant_fibre line.base) (constant_fibre filled)
    in
    let extended =
      Build.applied
        (Build.global extension.equiv_proof)
        [
          domain_level;
          last;
          domain;
          codomain;
          equivalence <@> line.one <@> line.proof;
          target;
          extent;
          partial;
        ]
    in
    Build.applied
      (Build.global extension.sub_out)
      [ max_level; fibre_type; extent; partial; extended ]
  in
  { unglue; side = (fun i -> (side_level <@> i, side i)); back; fibre }

(* Agda's two transport rules have the same generalized composition
   over the base and the same final correction along the fibre path.
   The map back to the base and the extension proof depend on the
   system. Keep all three coordinate binders distinct. *)
let transport (engine : Operands.engine) st id (names : Term.kan_names) size
    level face sides carrier extent base ~system ~eliminate =
  try
    let kit = supported st.Term.universe_kit in
    require (st.faces.path_elim >= 0 && st.faces.union >= 0);
    let stationary =
      stationary_base engine st size ~system ~eliminate face carrier extent
    in
    let glue =
      match system with
      | Universe ->
          require
            (computes_universe engine st id ~eliminate carrier extent base);
          None
      | Glue (glue, side_level, equivalence) ->
          require
            (computes_glue engine st id ~eliminate ~stationary carrier extent
               base);
          require (closed_data engine st size carrier);
          let extension = supported kit.extension in
          require
            (size > 0 && size < 4096 && glue.uniform_paths = Some kit.fibre_path);
          Some (glue, extension, side_level, equivalence)
    in
    let uniform = supported (Interval.uniform_face engine st names size face) in
    let zero = Term.VDef (names.endpoints.zero, []) in
    let one = Term.VDef (names.endpoints.one, []) in
    let abstract =
      let quote =
        match system with
        | Universe -> Eval_readback.quote
        | Glue _ -> Eval_quotation.quote_faces
      in
      Function.close_transport_line engine st size
        (Function.abstract_line ~quote engine st size)
    in
    let face = abstract face in
    let total i =
      Interval.interval_endpoint st (engine.force st (engine.apply st face i))
      = Some Term.Interval_one
    in
    require (total one <> eliminate && (stationary || total zero = eliminate));
    let builder = Build.create () in
    let capture = Build.capture builder in
    let evaluate term =
      let body = term 0 in
      engine.eval st (Build.environment builder) body
    in
    (* Captures number the environment, so their order is significant. *)
    let level = capture (abstract level) in
    let carrier = capture (abstract carrier) in
    let sides = capture (abstract sides) in
    let uniform = capture uniform in
    let face = capture face in
    let extent = capture extent in
    let base = capture base in
    let zero = capture zero in
    let one = capture one in
    let proof = capture (Term.VDef (Term.erased, [])) in
    let line =
      { level; carrier; sides; uniform; face; extent; base; zero; one; proof }
    in
    let { unglue; side; back; fibre } =
      match glue with
      | None -> universe_fibration st id names kit line
      | Some (glue, extension, side_level, equivalence) ->
          let equivalence = capture (abstract equivalence) in
          let side_level = capture (abstract side_level) in
          glue_fibration st names glue extension line ~side_level ~equivalence
    in
    let negate, join, meet = (negate names, join names, meet names) in
    let union = union st in
    let compose level carrier extent walls start =
      Build.applied
        (Build.global st.faces.hcomp)
        [ level; carrier; extent; walls; start ]
    in
    let fill i =
      move id
        (fun j -> fst (side (meet i j)))
        (fun j -> snd (side (meet i j)))
        (join extent (negate i))
        base
    in
    let forward i value =
      move id
        (fun j -> level <@> join j i)
        (fun j -> carrier <@> join j i)
        i value
    in
    let fixed = join extent uniform in
    let last = level <@> one and codomain = carrier <@> one in
    let bottom = capture (evaluate (forward zero (unglue zero))) in
    let walls i =
      let wall =
        union (level <@> i) (carrier <@> i) extent uniform (unglue i)
          (back i (fill i))
      in
      union last codomain fixed (negate fixed)
        (forward i (wall <@> proof))
        bottom
    in
    let target =
      capture
        (evaluate
           (compose last codomain
              (join fixed (negate fixed))
              (Build.lambda "i" walls) bottom))
    in
    let fibre = fibre ~target ~filled:(fill one) in
    let point depth = Term.Proj (fibre depth, 0, kit.fibre_point) in
    let path depth = Term.Proj (fibre depth, 1, kit.fibre_path) in
    if not eliminate then Some (evaluate point)
    else
      let final_face = face <@> one in
      let correction j =
        let along_path =
          Build.applied
            (Build.global st.faces.path_elim)
            [
              last;
              Build.lambda "i" (fun _ -> codomain);
              back one point;
              target;
              path;
              j;
            ]
        in
        union last codomain final_face extent along_path target
      in
      Some
        (evaluate
           (compose last codomain (join final_face extent)
              (Build.lambda "j" correction)
              target))
  with Unsupported -> None

type box_map =
  | Reversed of int * Term.value
  | Equivalence of int * Term.value * Term.value

(* The outer box contributes the unglued walls. On the inner face
   fill the outer box up to i and map the result to the base. *)
let unglue_box (engine : Operands.engine) st id (names : Term.kan_names) map
    level face family carrier extent sides base =
  let builder = Build.create () in
  let capture = Build.capture builder in
  let level = capture level in
  let face = capture face in
  let family = capture family in
  let carrier = capture carrier in
  let extent = capture extent in
  let sides = capture sides in
  let base = capture base in
  let negate, join, meet = (negate names, join names, meet names) in
  let union = union st in
  let proof = Build.global Term.erased in
  let compose level carrier extent walls start =
    Build.applied
      (Build.global st.Term.faces.hcomp)
      [ level; carrier; extent; Build.lambda "i" walls; start ]
  in
  let wall i = sides <@> i <@> proof in
  let fill level carrier i =
    compose level carrier
      (join extent (negate i))
      (fun j -> union level carrier extent (negate i) (wall (meet i j)) base)
      base
  in
  let unglue, back =
    match map with
    | Reversed (transport, sub) ->
        let sub = capture sub in
        let side i = family <@> i <@> proof in
        let unglue value =
          Build.applied (Build.global id) [ level; face; family; sub; value ]
        in
        let back i =
          move transport
            (fun _ -> level)
            (fun j -> side (negate j))
            (Build.global names.endpoints.zero)
            (fill level (side (Build.global names.endpoints.one)) i)
        in
        (unglue, back)
    | Equivalence (equiv_fun, side_level, equivalence) ->
        let side_level = capture side_level in
        let equivalence = capture equivalence in
        let side = family <@> proof in
        let unglue value =
          Build.applied (Build.global id)
            [ level; side_level; carrier; face; family; equivalence; value ]
        in
        let back i =
          Build.applied (Build.global equiv_fun)
            [
              side_level;
              level;
              side;
              carrier;
              equivalence <@> proof;
              fill side_level side i;
            ]
        in
        (unglue, back)
  in
  let walls i = union level carrier extent face (unglue (wall i)) (back i) in
  Term.enter st;
  let body = compose level carrier (join extent face) walls (unglue base) 0 in
  let result = engine.eval st (Build.environment builder) body in
  st.depth <- st.depth - 1;
  result
