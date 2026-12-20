module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Levels = Eval_levels
module Limits = Eval_limits
module Operands = Eval_operands
module Paths = Eval_paths
module Readback = Eval_readback
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* The walls of a composition at Nat: every leaf reads the base literal,
   every leaf exposes a successor, or neither. *)
type nat_walls = Same_literal | Peeled of Term.term | Mixed_walls

(* On the total face primHComp returns the final wall. At function
   types it composes pointwise. Paths, numerals and inductive
   products have separate rules below. *)
let rec composition (engine : Operands.engine) st id (names : Term.kan_names)
    level type_ face sides base rest arguments =
  Term.tick st;
  let face = engine.force st face in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one ->
      engine.apply_all st
        (engine.apply st
           (engine.apply st sides (Term.VDef (names.Term.endpoints.one, [])))
           (Term.VDef (Term.erased, [])))
        rest
  | _ -> (
      let type_ = engine.force st type_ in
      let stuck () = Interval.interval_stuck id arguments [ face; type_ ] in
      match type_ with
      | Term.VPi (binder, domain, codomain) -> (
          let fibrant =
            match engine.force st domain with
            | Term.VDef (head, []) when head = names.interval -> true
            | domain ->
                binder.Term.transport_levels <> Term.Unknown_levels
                || Function.type_in_universe engine st
                     (Limits.rigid_bound engine st type_)
                     domain
          in
          if not fibrant then stuck ()
          else
            match rest with
            | argument :: rest ->
                let level =
                  match binder.transport_levels with
                  | Term.Unknown_levels -> level
                  | Term.Closed_levels (_, c) -> Term.VLevel (c, [])
                  | Term.Open_levels (_, c) ->
                      engine.eval st codomain.Term.env c
                in
                (* [λ i o → u i o x], with [u] and [x] in its environment. *)
                let sides =
                  Term.VLam
                    ( Term.explicit "i",
                      {
                        Term.env =
                          [
                            { Term.operand_raw = argument };
                            { Term.operand_raw = sides };
                          ];
                        Term.body =
                          Term.Lam
                            ( { (Term.explicit "o") with Term.irrelevant = true },
                              Term.App
                                ( Term.App
                                    ( Term.App (Term.Var 3, Term.Var 1),
                                      Term.Var 0 ),
                                  Term.Var 2 ) );
                      } )
                in
                engine.apply_all st
                  (engine.apply_global st id
                     [
                       level;
                       engine.instantiate st codomain argument;
                       face;
                       sides;
                       engine.apply st base argument;
                     ])
                  rest
            | [] ->
                (* As for [transp], the composition of functions is the lambda
                   that applies it. *)
                Term.VLam
                  ( binder,
                    {
                      Term.env =
                        [
                          {
                            Term.operand_raw =
                              Term.VDef (id, Term.spine_of arguments);
                          };
                        ];
                      Term.body = Term.App (Term.Var 1, Term.Var 0);
                    } ))
      | Term.VDef
          (p, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp l ])
        when p = st.Term.faces.path && st.faces.path_elim >= 0
             && st.faces.union >= 0 -> (
          let y = Operands.force_operand st y in
          let x = Operands.force_operand st x in
          let family = Operands.force_operand st family in
          let l = Operands.force_operand st l in
          match rest with
          | [] -> stuck ()
          | point :: rest ->
              (* Agda's doPathPKanOp fixes the two endpoints in the
                 new direction. At an interior point the original wall
                 and base must both use path application. *)
              let b = Build.create () in
              let cap = Build.capture b in
              let l = cap l
              and family = cap family
              and x = cap x
              and y = cap y
              and j = cap point
              and phi = cap face in
              let at path =
                Build.applied
                  (Build.global st.faces.path_elim)
                  [ l; family; x; y; path; j ]
              in
              let side t = Build.lambda ~irrelevant:true "o" (fun _ -> t) in
              let neg = Build.global names.negation <@> j in
              let join a c = Build.global names.endpoints.max <@> a <@> c in
              let dimension = join neg j in
              let combine a c u v =
                Build.applied
                  (Build.global st.faces.union)
                  [ l; a; c; side (family <@> j); u; v ]
              in
              let walls = cap sides in
              let system =
                Build.lambda "i" (fun i ->
                    combine phi dimension
                      (side (at (walls <@> i <@> Build.global Term.erased)))
                      (combine j neg (side y) (side x)))
              in
              let body =
                Build.applied (Build.global id)
                  [ l; family <@> j; join phi dimension; system; at (cap base) ]
                  0
              in
              engine.apply_all st
                (engine.eval st (Build.environment b) body)
                rest)
      | Term.VDef (head, [])
        when st.nat_suc >= 0 && st.faces.union >= 0 && rest = []
             && head = (Term.constructor_info st st.nat_suc).Term.datatype
             && (not (Term.global st head).Term.sealed)
             && st.operand_capture = None
             && not (Operands.rewriting_active st) ->
          Term.enter st;
          let value =
            compose_successors engine st id level type_ face sides
              (engine.force st base) arguments
          in
          st.depth <- st.depth - 1;
          value
      | Term.VDef (head, (_ :: _ as params))
        when rest = [] && id = st.faces.hcomp && st.faces.union >= 0
             && st.operand_capture = None
             && (not (Operands.rewriting_active st))
             && Paths.plain_data st head -> (
          Term.enter st;
          let result =
            Eval_compositions.product engine st head params face sides base
          in
          st.depth <- st.depth - 1;
          match result with Some v -> v | None -> stuck ())
      | _ -> stuck ())

(* Agda's compData pushes a composition at Nat through a common
   constructor. A closed numeral is a literal here, so read a nonzero
   literal base or wall as the successor of its predecessor. Return a
   literal base when every wall reads the same literal. Otherwise open
   the wall at a fresh coordinate, above every live capture and the face,
   and read each leaf of its partial unions at a fresh proof. When every
   leaf exposes suc, keep the unions and the original extent and compose
   their predecessors over the predecessor of the base. *)
and compose_successors (engine : Operands.engine) st id level type_ face sides
    base arguments =
  let stuck () = Interval.interval_stuck id arguments [ face; type_; base ] in
  let literal, predecessor =
    match base with
    | Term.VCon (c, [ pred ]) when c = st.Term.nat_suc ->
        let pred = Operands.force_operand st pred in
        (None, Some pred)
    | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ->
        ( Some number,
          if Term.natural_zero number then None
          else Some (Term.VLit (Term.natural_pred number)) )
    | _ -> (None, None)
  in
  if literal = None && predecessor = None then stuck ()
  else
    let size =
      max
        (Limits.rigid_bound engine st face)
        (Limits.transport_bound engine st sides)
    in
    match
      (nat_walls engine st literal (predecessor <> None) size sides, predecessor)
    with
    | Same_literal, _ -> base
    | Peeled body, Some pred ->
        Term.charge st size;
        let env = Operands.Identity_environment.make size in
        let walls = Term.VLam (Term.explicit "j", { Term.env; Term.body }) in
        Term.VCon
          ( st.nat_suc,
            [
              {
                Term.operand_raw =
                  engine.apply_global st id [ level; type_; face; walls; pred ];
              };
            ] )
    | Mixed_walls, _
      when Interval.literal_walls engine st size face sides literal ->
        base
    | (Peeled _ | Mixed_walls), _ -> stuck ()

(* One walk over the wall at coordinate [size], reading each leaf of its
   partial unions at a fresh proof [size + 1]. [Same_literal] means every
   leaf reads [literal]. [Peeled] is the wall with every leaf replaced by
   its predecessor, quoted under the coordinate, when [peel] is requested
   and every leaf exposes suc or a nonzero literal. The walk stops at the
   first leaf that rules out both. *)
and nat_walls (engine : Operands.engine) st literal peel size sides =
  let proof = Term.VRigid (size + 1, []) in
  let same = ref (literal <> None) in
  let leaf body =
    Some (Term.Lam ({ (Term.explicit "o") with Term.irrelevant = true }, body))
  in
  (* [walk] returns the peeled partial while peeling is still possible. *)
  let rec walk peeling partial =
    Term.tick st;
    match engine.force st partial with
    | Term.VDef
        ( u,
          Term.EApp rhs
          :: Term.EApp lhs
          :: ([ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ] as prefix)
        )
      when u = st.Term.faces.union -> (
        let rhs = Operands.force_operand st rhs in
        let lhs = Operands.force_operand st lhs in
        Term.enter st;
        let left = walk peeling lhs in
        let right =
          if left = None && not !same then None
          else walk (peeling && left <> None) rhs
        in
        st.depth <- st.depth - 1;
        match (left, right) with
        | Some l, Some r ->
            let head =
              Readback.quote_line engine st (size + 1) (Term.VDef (u, prefix))
            in
            Some (Term.App (Term.App (head, l), r))
        | _ -> None)
    | partial -> (
        match engine.force st (engine.apply st partial proof) with
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ->
            (match literal with
            | Some expected when !same ->
                same := Term.equal_literals expected number
            | _ -> same := false);
            if peeling && not (Term.natural_zero number) then
              leaf (Term.Lit (Term.natural_pred number))
            else None
        | Term.VCon (s, [ n ]) when peeling && s = st.nat_suc ->
            let n = Operands.force_operand st n in
            same := false;
            leaf (Readback.quote_line engine st (size + 2) n)
        | _ ->
            same := false;
            None)
  in
  let peeled = walk peel (engine.apply st sides (Term.VRigid (size, []))) in
  if !same then Same_literal
  else match peeled with Some body -> Peeled body | None -> Mixed_walls

(* [primComp {ℓ} A {φ} u a] is [u i1 1=1] where [φ] is [i1]. Otherwise it is
   upstream's [mkComp]:
     hcomp {ℓ i1} {A i1} {φ} (λ i o → forward i (u i o)) (forward i0 a)
     where forward r x = transp {λ i → ℓ (i ∨ r)} (λ i → A (i ∨ r)) r x.
   Decision 0621 records the rule. *)
and heterogeneous_composition (engine : Operands.engine) st ~transport
    ~composition (names : Term.kan_names) level family face sides base rest =
  Term.tick st;
  let face = engine.force st face in
  let one = names.Term.endpoints.one in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one ->
      engine.apply_all st
        (engine.apply st
           (engine.apply st sides (Term.VDef (one, [])))
           (Term.VDef (Term.erased, [])))
        rest
  | _ ->
      let builder = Build.create () in
      let level = Build.capture builder level
      and family = Build.capture builder family
      and face = Build.capture builder face
      and sides = Build.capture builder sides
      and base = Build.capture builder base in
      let max left right =
        Build.applied (Build.global names.endpoints.max) [ left; right ]
      in
      let forward r x =
        Build.applied (Build.global transport)
          [
            Build.lambda "i" (fun i -> level <@> max i r);
            Build.lambda "i" (fun i -> family <@> max i r);
            r;
            x;
          ]
      in
      let term =
        Build.applied (Build.global composition)
          [
            level <@> Build.global one;
            family <@> Build.global one;
            face;
            Build.lambda "i" (fun i ->
                Build.lambda ~irrelevant:true "o" (fun o ->
                    forward i (sides <@> i <@> o)));
            forward (Build.global names.endpoints.zero) base;
          ]
      in
      engine.apply_all st
        (engine.eval st (Build.environment builder) (term 0))
        rest

(* A dependent result follows the filler of the input box. *)
and split_path_composition (engine : Operands.engine) st fn data comp face sides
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
        Eval_compositions.motive_level engine st data x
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
            heterogeneous_composition engine st ~transport ~composition:comp
              names
              (Fields.constant_line target)
              (run line) face (run walls)
              (engine.apply_global st fn [ base ])
              rest
          in
          st.depth <- st.depth - 1;
          This result
      | Null -> Null)
  | _ -> Null

and has_path_branch st constructors branches i =
  if i = Array.length constructors then false
  else (
    Term.tick st;
    match Iarray.get branches i with
    | Some (count, _)
      when count > (Term.constructor_info st constructors.(i)).Term.fields ->
        true
    | _ -> has_path_branch st constructors branches (i + 1))

(* Agda generates a composition clause when splitting on a higher
   inductive datatype. A path branch binds interval coordinates in
   addition to the constructor fields. For a constant motive, map the
   function over the sides and base, keeping any trailing argument fixed. *)
and split_composition (engine : Operands.engine) st fn data comp face sides base
    rest slot env projection =
  let root = Term.global st fn in
  match
    ( (Term.global st comp).Term.definition,
      (Term.global st data).Term.definition,
      root.Term.definition )
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
      Term.Datatype
        {
          Term.indices = 0;
          Term.record = false;
          Term.defined = true;
          Term.constructors;
          _;
        },
      Term.Function { Term.tree = Some tree; _ } )
    when (not root.sealed)
         && (not (Term.global st data).Term.sealed)
         && (not (Operands.rewriting_active st))
         && (slot = 0 || rest = []) -> (
      (* A recursor can take its result type and its point and line
         cases before it splits. Only follow ordinary binders to the
         first split. Their values stay fixed over the composition. *)
      let prefix =
        if slot = 0 then [] else Operands.rev_values st (List.tl env) []
      in

      let rec locate tree type_ args =
        Term.tick st;
        match (tree, engine.force st type_, args) with
        | Term.Bind next, Term.VPi (_, _, codomain), arg :: more ->
            locate next (engine.instantiate st codomain arg) more
        | ( Term.Bind
              (Term.Split
                {
                  slot = split;
                  data = owner;
                  branches;
                  index_refinements = None;
                }),
            Term.VPi (_, domain, codomain),
            [] )
          when split = slot && owner = data
               && (match engine.force st domain with
                  | Term.VDef (input, _) -> input = data
                  | _ -> false)
               && has_path_branch st constructors branches 0 ->
            This codomain
        | _ -> Null
      in
      match locate tree root.type_value prefix with
      | Null -> Null
      | This codomain when Term.free_in 0 codomain.Term.body ->
          if
            slot = 0 && projection = None
            && List.compare_length_with rest 1 <= 0
          then
            split_path_composition engine st fn data comp face sides base rest
              codomain
          else Null
      | This codomain -> (
          let map ?(transport = false) ?(projection = projection) level target =
            let builder = Build.create () in
            let call =
              Build.applied (Build.global fn)
                (List.map (Build.capture builder) prefix)
            in
            let u = Build.capture builder sides in
            let args = List.map (Build.capture builder) rest in
            let term =
              Build.lambda "i"
                (fun i ->
                  Build.lambda ~irrelevant:true "o" (fun o ->
                      let image =
                        Build.applied call ((u <@> i <@> o) :: args)
                      in
                      match projection with
                      | None -> image
                      | Some (field, id) ->
                          fun depth -> Term.Proj (image depth, field, id)))
                0
            in
            let mapped = engine.eval st (Build.environment builder) term in
            let start = engine.apply_global st fn (prefix @ (base :: rest)) in
            let start =
              match projection with
              | None -> start
              | Some (field, id) -> engine.project st start field id
            in
            if transport then (
              Term.enter st;
              let answer =
                heterogeneous_composition engine st
                  ~transport:st.faces.transport ~composition:comp names
                  (Fields.constant_line level)
                  (Fields.constant_line target)
                  face mapped start []
              in
              st.depth <- st.depth - 1;
              This answer)
            else
              This
                (Term.VDef
                   ( comp,
                     [
                       Term.EApp { Term.operand_raw = start };
                       Term.EApp { Term.operand_raw = mapped };
                       Term.EApp { Term.operand_raw = face };
                       Term.EApp { Term.operand_raw = target };
                       Term.EApp { Term.operand_raw = level };
                     ] ))
          in
          let result = engine.force st (engine.instantiate st codomain base) in
          let closed = function
            | Term.VSort (Term.VUniverse level) as target ->
                map (Levels.level_successor engine st level) target
            | Term.VDef (id, []) as target -> (
                match
                  ( (Term.global st id).Term.definition,
                    (Term.global st id).Term.type_value )
                with
                | ( Term.Datatype
                      {
                        Term.record = false;
                        Term.indices = 0;
                        Term.parameters = 0;
                        Term.defined = true;
                        _;
                      },
                    Term.VSort (Term.VUniverse level) )
                  when not (Term.global st id).Term.sealed ->
                    map level target
                | _ -> Null)
            | _ -> Null
          in
          match (projection, result, rest) with
          | Some (field, proj), Term.VDef (head, params), []
            when head >= 0 && not (Term.global st head).Term.sealed -> (
              (* Project only independent fields of an eta record. A
                 dependent second field needs the first field's filler. *)
              match (Term.global st head).Term.definition with
              | Term.Datatype info
                when info.Term.record && info.defined && info.eta && field >= 0
                     && field < Array.length info.transport_parameters
                     && field < Array.length info.projections
                     && info.projections.(field) = proj
                     && List.compare_length_with params info.parameters = 0
                     && List.for_all
                          (function Term.EApp _ -> true | _ -> false)
                          params -> (
                  let parameter pos =
                    engine.force st
                      (List.nth (Operands.arguments_of st params) pos)
                  in
                  match info.transport_parameters.(field) with
                  | Term.Type_parameter pos -> closed (parameter pos)
                  | Term.Family_parameter { position; _ } -> (
                      match parameter position with
                      | Term.VLam (_, body)
                        when not (Term.free_in 0 body.Term.body) ->
                          closed
                            (engine.force st
                               (engine.instantiate st body
                                  (Term.VDef (Term.erased, []))))
                      | _ when field = 1 ->
                          (* A dependent second field follows the filler
                             of the first. Compose the whole pair. *)
                          let rec level type_ args =
                            Term.tick st;
                            match (engine.force st type_, args) with
                            | Term.VPi (_, _, body), x :: xs ->
                                level (engine.instantiate st body x) xs
                            | Term.VSort (Term.VUniverse level), [] -> (
                                match map ~projection:None level result with
                                | This pair ->
                                    This (engine.project st pair field proj)
                                | Null -> Null)
                            | _ -> Null
                          in
                          level (Term.global st head).type_value
                            (Operands.arguments_of st params)
                      | _ -> Null)
                  | _ -> Null)
              | _ -> Null)
          | Some _, _, _ -> Null
          | None, Term.VSort (Term.VUniverse level), [] ->
              map (Levels.level_successor engine st level) result
          (* Agda's generated hcomp clause uses comp, so a split into a
             parameterised datatype transports the mapped sides and base
             along the constant line of the result. On another instance
             of the same HIT this transport can compute. *)
          | None, Term.VDef (head, (Term.EApp _ :: _ as params)), []
            when slot <= 32 && st.operand_capture = None
                 && st.call_inference = Term.Unique
                 && comp = st.faces.hcomp && st.faces.transport >= 0
                 && (not (Term.global st comp).sealed)
                 && (not (Term.global st st.faces.transport).sealed)
                 && (match (Term.global st st.faces.transport).definition with
                    | Term.Primitive (Term.Kan (Term.Transport, other)) ->
                        other = names
                    | _ -> false)
                 && (if head = data then Paths.suspension_edge st head <> Null
                     else Paths.plain_data st head)
                 && List.compare_length_with params
                      (Term.datatype_info st head).parameters
                    = 0
                 && List.for_all
                      (function Term.EApp _ -> true | _ -> false)
                      params ->
              let rec apply ty args =
                Term.tick st;
                match (engine.force st ty, args) with
                | Term.VPi (_, _, body), x :: xs ->
                    apply (engine.instantiate st body x) xs
                | Term.VSort (Term.VUniverse level), [] ->
                    map ~transport:true level result
                | _ -> Null
              in
              apply (Term.global st head).type_value
                (Operands.arguments_of st params)
          | _ when slot <> 0 -> Null
          | None, Term.VPi (_, Term.VDef (id, []), body), [ arg ]
            when id = data && not (Term.free_in 0 body.Term.body) ->
              closed (engine.force st (engine.instantiate st body arg))
          | None, result, [] -> closed result
          | _ -> Null))
  | _ -> Null
