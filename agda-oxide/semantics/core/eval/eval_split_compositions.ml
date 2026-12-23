module Compositions = Eval_compositions
module Faces = Eval_faces
module Fields = Eval_fields
module Interval = Eval_interval
module Levels = Eval_levels
module Limits = Eval_limits
module Operands = Eval_operands
module Paths = Eval_paths
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

let rec has_path_branch st constructors branches i =
  if i = Array.length constructors then false
  else (
    Term.tick st;
    match Iarray.get branches i with
    | Some (count, _)
      when count > (Term.constructor_info st constructors.(i)).Term.fields ->
        true
    | _ -> has_path_branch st constructors branches (i + 1))

(* A dependent result follows the filler of the input box. *)
let split_path_composition (engine : Operands.engine) st fn data comp face sides
    base rest codomain =
  let transport = st.Term.faces.transport in
  match
    ( (Term.global st comp).Term.definition,
      (Term.global st data).Term.type_value )
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
      Term.VSort (Term.VUniverse level) )
    when transport >= 0 && comp = st.faces.hcomp
         && Interval.path_transport_ready st names
         && st.operand_capture = None
         && (not (Term.global st transport).Term.sealed)
         && (not (Term.global st comp).Term.sealed)
         && (match (Term.global st st.faces.union).Term.definition with
            | Term.Primitive (Term.Partial_union ep) -> ep = names.endpoints
            | _ -> false)
         &&
         match (Term.global st transport).Term.definition with
         | Term.Primitive (Term.Kan (Term.Transport, ns)) -> ns = names
         | _ -> false -> (
      let motive = Term.VLam (Term.explicit "x", codomain) in
      let x = Term.VRigid (Limits.rigid_bound engine st motive, []) in
      match
        Compositions.motive_level engine st data x
          (engine.force st (engine.instantiate st codomain x))
      with
      | This target ->
          let b = Build.create () in
          let cap = Build.capture b in
          let l = cap level
          and ty = Build.global data
          and phi = cap face
          and u = cap sides
          and a = cap base
          and family = cap motive in
          let side = Build.lambda ~irrelevant:true "o" in
          let fill i =
            let neg = Build.global names.negation <@> i in
            let wall j =
              let ij = Build.global names.endpoints.min <@> i <@> j in
              Build.applied
                (Build.global st.faces.union)
                [
                  l;
                  phi;
                  neg;
                  side (fun _ -> ty);
                  side (fun o -> u <@> ij <@> o);
                  side (fun _ -> a);
                ]
            in
            Build.applied (Build.global comp)
              [
                l;
                ty;
                Build.global names.endpoints.max <@> phi <@> neg;
                Build.lambda "j" wall;
                a;
              ]
          in
          let line = Build.lambda "i" (fun i -> family <@> fill i) in
          let walls =
            Build.lambda "i" (fun i ->
                side (fun o -> Build.global fn <@> (u <@> i <@> o)))
          in
          let env = Build.environment b in
          let run term = engine.eval st env (term 0) in
          Term.enter st;
          let result =
            Faces.heterogeneous_composition engine st ~transport
              ~composition:comp names
              (Fields.constant_line target)
              (run line) face (run walls)
              (engine.apply_global st fn [ base ])
              rest
          in
          st.depth <- st.depth - 1;
          This result
      | Null -> Null)
  | _ -> Null

(* A recursor can take its result type and its point and line
   cases before it splits. Only follow ordinary binders to the
   first split. Their values stay fixed over the composition. *)
let rec result_family (engine : Operands.engine) st data constructors slot tree
    type_ arguments =
  Term.tick st;
  match (tree, engine.force st type_, arguments) with
  | Term.Bind next, Term.VPi (_, _, codomain), argument :: rest ->
      result_family engine st data constructors slot next
        (engine.instantiate st codomain argument)
        rest
  | ( Term.Bind
        (Term.Split
          { slot = split; data = owner; branches; index_refinements = None }),
      Term.VPi (_, domain, codomain),
      [] )
    when split = slot && owner = data
         && (match engine.force st domain with
            | Term.VDef (input, _) -> input = data
            | _ -> false)
         && has_path_branch st constructors branches 0 ->
      This codomain
  | _ -> Null

(* A split function applied to a composition of its input. [prefix] holds
   the arguments before the split. *)
type call = {
  fn : int;
  prefix : Term.value list;
  composition : int;
  names : Term.kan_names;
  face : Term.value;
  sides : Term.value;
  base : Term.value;
}

(* The function mapped over the sides and the base, with the arguments
   [rest] after the split held fixed. *)
let images (engine : Operands.engine) st call ~projection rest =
  let builder = Build.create () in
  let fn =
    Build.applied (Build.global call.fn)
      (List.map (Build.capture builder) call.prefix)
  in
  let sides = Build.capture builder call.sides in
  let arguments = List.map (Build.capture builder) rest in
  let image i o =
    let image = Build.applied fn ((sides <@> i <@> o) :: arguments) in
    match projection with
    | None -> image
    | Some (field, id) -> fun depth -> Term.Proj (image depth, field, id)
  in
  let mapped =
    Build.lambda "i" (fun i -> Build.lambda ~irrelevant:true "o" (image i)) 0
  in
  let sides = engine.eval st (Build.environment builder) mapped in
  let base =
    engine.apply_global st call.fn (call.prefix @ (call.base :: rest))
  in
  match projection with
  | None -> #(sides, base)
  | Some (field, id) -> #(sides, engine.project st base field id)

let compose_images engine st call ~projection rest level target =
  let #(sides, base) = images engine st call ~projection rest in
  This
    (Term.VDef
       ( call.composition,
         Term.spine_of [ level; target; call.face; sides; base ] ))

(* Compose along the constant line at [target], then apply [rest]. *)
let transport_images engine st call rest level target =
  let #(sides, base) = images engine st call ~projection:None [] in
  Term.enter st;
  let result =
    Faces.heterogeneous_composition engine st ~transport:st.faces.transport
      ~composition:call.composition call.names
      (Fields.constant_line level)
      (Fields.constant_line target)
      call.face sides base rest
  in
  st.depth <- st.depth - 1;
  This result

(* A result in a universe or in a datatype without parameters. *)
let compose_closed (engine : Operands.engine) st call ~projection rest target =
  match target with
  | Term.VSort (Term.VUniverse level) ->
      compose_images engine st call ~projection rest
        (Levels.level_successor engine st level)
        target
  | Term.VDef (id, []) -> (
      match Term.global st id with
      | {
       Term.sealed = false;
       definition =
         Term.Datatype
           { record = false; indices = 0; parameters = 0; defined = true; _ };
       type_value = Term.VSort (Term.VUniverse level);
       _;
      } ->
          compose_images engine st call ~projection rest level target
      | _ -> Null)
  | _ -> Null

let only_applications spine =
  List.for_all (function Term.EApp _ -> true | _ -> false) spine

(* Project only independent fields of an eta record. A
   dependent second field needs the first field's filler. *)
let compose_field (engine : Operands.engine) st call record head parameters
    ~field ~projection =
  let parameter position =
    engine.force st (List.nth (Operands.arguments_of st parameters) position)
  in
  let closed target =
    compose_closed engine st call
      ~projection:(Some (field, projection))
      [] target
  in
  match (Term.global st head).Term.definition with
  | Term.Datatype info
    when info.Term.record && info.defined && info.eta && field >= 0
         && field < Array.length info.transport_parameters
         && field < Array.length info.projections
         && info.projections.(field) = projection
         && List.compare_length_with parameters info.parameters = 0
         && only_applications parameters -> (
      match info.transport_parameters.(field) with
      | Term.Type_parameter position -> closed (parameter position)
      | Term.Family_parameter { position; _ } -> (
          match parameter position with
          | Term.VLam (_, body) when not (Term.free_in 0 body.Term.body) ->
              closed
                (engine.force st
                   (engine.instantiate st body (Term.VDef (Term.erased, []))))
          | _ when field = 1 -> (
              (* A dependent second field follows the filler
                 of the first. Compose the whole pair. *)
              match Compositions.data_level engine st head parameters with
              | Null -> Null
              | This level -> (
                  match
                    compose_images engine st call ~projection:None [] level
                      record
                  with
                  | This pair -> This (engine.project st pair field projection)
                  | Null -> Null))
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* A constant motive. Map the function over the sides and base, and
   choose the composition by the shape of the result. *)
let compose_constant (engine : Operands.engine) st call ~projection ~data ~slot
    rest codomain =
  let result = engine.force st (engine.instantiate st codomain call.base) in
  match (projection, result, rest) with
  | Some (field, projection), Term.VDef (head, parameters), []
    when head >= 0 && not (Term.global st head).Term.sealed ->
      compose_field engine st call result head parameters ~field ~projection
  | Some _, _, _ -> Null
  | None, Term.VSort (Term.VUniverse level), [] ->
      compose_images engine st call ~projection:None []
        (Levels.level_successor engine st level)
        result
  (* Agda's generated hcomp clause uses comp, so a split into a
     parameterised datatype transports the mapped sides and base
     along the constant line of the result. On another instance
     of the same HIT this transport can compute. *)
  | None, Term.VDef (head, (Term.EApp _ :: _ as parameters)), []
    when slot <= 32 && st.operand_capture = None
         && st.call_inference = Term.Unique
         && Compositions.transport_ready st call.composition call.names
         && (if head = data then Paths.suspension_edge st head <> Null
             else Paths.plain_data st head)
         && List.compare_length_with parameters
              (Term.datatype_info st head).parameters
            = 0
         && only_applications parameters -> (
      match Compositions.data_level engine st head parameters with
      | This level -> transport_images engine st call [] level result
      | Null -> Null)
  | None, Term.VPi (_, domain, body), _
    when slot > 0 && slot <= 32 && st.operand_capture = None
         && Compositions.transport_ready st call.composition call.names
         && Interval.path_transport_ready st call.names -> (
      match Compositions.arrow_level engine st data domain body with
      | This level -> transport_images engine st call rest level result
      | Null -> Null)
  | _ when slot <> 0 -> Null
  | None, Term.VPi (_, Term.VDef (id, []), body), [ argument ]
    when id = data && not (Term.free_in 0 body.Term.body) ->
      compose_closed engine st call ~projection:None rest
        (engine.force st (engine.instantiate st body argument))
  | None, result, [] -> compose_closed engine st call ~projection:None [] result
  | _ -> Null

(* Agda generates a composition clause when splitting on a higher
   inductive datatype. A path branch binds interval coordinates in
   addition to the constructor fields. For a constant motive, map the
   function over the sides and base, keeping any trailing argument fixed. *)
let split_composition (engine : Operands.engine) st fn data comp face sides base
    rest slot env projection =
  let root = Term.global st fn in
  match
    ( (Term.global st comp).Term.definition,
      (Term.global st data).Term.definition,
      root.Term.definition )
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
      Term.Datatype
        { indices = 0; record = false; defined = true; constructors; _ },
      Term.Function { tree = Some tree; _ } )
    when (not root.sealed)
         && (not (Term.global st data).Term.sealed)
         && (not (Operands.rewriting_active st))
         && (slot = 0 || rest = []
            || slot <= 32 && st.operand_capture = None
               && List.compare_length_with rest 1 = 0) -> (
      let prefix =
        if slot = 0 then [] else Operands.rev_values st (List.tl env) []
      in
      match
        result_family engine st data constructors slot tree root.type_value
          prefix
      with
      | Null -> Null
      | This codomain when Term.free_in 0 codomain.Term.body ->
          if
            slot = 0 && projection = None
            && List.compare_length_with rest 1 <= 0
          then
            split_path_composition engine st fn data comp face sides base rest
              codomain
          else Null
      | This codomain ->
          let call =
            { fn; prefix; composition = comp; names; face; sides; base }
          in
          compose_constant engine st call ~projection ~data ~slot rest codomain)
  | _ -> Null
