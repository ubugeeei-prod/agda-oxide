module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Levels = Eval_levels
module Limits = Eval_limits
module Operands = Eval_operands
module Paths = Eval_paths
module ProductCompositions = Eval_product_compositions
module Readback = Eval_readback
module Specialization = Eval_specialization
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* The walls of a composition at Nat: every leaf reads the base literal,
   every leaf exposes a successor, or neither. *)
type nat_walls = Same_literal | Peeled of Term.term | Mixed_walls

(* The wall of a composition whose face holds everywhere. *)
let final_wall (engine : Operands.engine) st (names : Term.kan_names) sides rest
    =
  let last = Term.VDef (names.endpoints.one, []) in
  let wall = engine.apply st sides last in
  let value = engine.apply st wall (Term.VDef (Term.erased, [])) in
  engine.apply_all st value rest

let irrelevant_proof = { (Term.explicit "o") with Term.irrelevant = true }

(* [λ i o → u i o x], with [u] and [x] in its environment. *)
let sides_at sides argument =
  let applied =
    Term.App
      (Term.App (Term.App (Term.Var 3, Term.Var 1), Term.Var 0), Term.Var 2)
  in
  Term.VLam
    ( Term.explicit "i",
      {
        Term.env =
          [ { Term.operand_raw = argument }; { Term.operand_raw = sides } ];
        body = Term.Lam (irrelevant_proof, applied);
      } )

(* Functions compose pointwise when their domain is fibrant. As for
   [transp], an unapplied composition is the lambda that applies it. *)
let compose_functions (engine : Operands.engine) st id names level type_ binder
    domain (codomain : Term.closure) face sides base rest arguments =
  let fibrant =
    match engine.force st domain with
    | Term.VDef (head, []) when head = names.Term.interval -> true
    | domain ->
        binder.Term.transport_levels <> Term.Unknown_levels
        || Function.type_in_universe engine st
             (Limits.rigid_bound engine st type_)
             domain
  in
  if not fibrant then Interval.interval_stuck id arguments [ face; type_ ]
  else
    match rest with
    | [] ->
        let stuck = Term.VDef (id, Term.spine_of arguments) in
        Term.VLam
          ( binder,
            {
              Term.env = [ { Term.operand_raw = stuck } ];
              body = Term.App (Term.Var 1, Term.Var 0);
            } )
    | argument :: rest ->
        let level =
          match binder.transport_levels with
          | Term.Unknown_levels -> level
          | Term.Closed_levels (_, level) -> Term.VLevel (level, [])
          | Term.Open_levels (_, level) -> engine.eval st codomain.env level
        in
        let base = engine.apply st base argument in
        let result = engine.instantiate st codomain argument in
        engine.apply_all st
          (engine.apply_global st id
             [ level; result; face; sides_at sides argument; base ])
          rest

(* Agda's doPathPKanOp fixes the two endpoints in the
   new direction. At an interior point the original wall
   and base must both use path application. *)
let compose_path_at (engine : Operands.engine) st id (names : Term.kan_names)
    ~level ~family ~left ~right ~point face sides base =
  let builder = Build.create () in
  let capture = Build.capture builder in
  let level = capture level in
  let family = capture family in
  let left = capture left in
  let right = capture right in
  let point = capture point in
  let face = capture face in
  let at path =
    Build.applied
      (Build.global st.Term.faces.path_elim)
      [ level; family; left; right; path; point ]
  in
  let constant value = Build.lambda ~irrelevant:true "o" (fun _ -> value) in
  let negated = Build.global names.negation <@> point in
  let join i j = Build.global names.endpoints.max <@> i <@> j in
  let endpoints = join negated point in
  let union i j on_i on_j =
    Build.applied
      (Build.global st.faces.union)
      [ level; i; j; constant (family <@> point); on_i; on_j ]
  in
  let sides = capture sides in
  let walls i =
    union face endpoints
      (constant (at (sides <@> i <@> Build.global Term.erased)))
      (union point negated (constant right) (constant left))
  in
  let body =
    Build.applied (Build.global id)
      [
        level;
        family <@> point;
        join face endpoints;
        Build.lambda "i" walls;
        at (capture base);
      ]
      0
  in
  engine.eval st (Build.environment builder) body

(* One walk over the wall at coordinate [size], reading each leaf of its
   partial unions at a fresh proof [size + 1]. [Same_literal] means every
   leaf reads [literal]. [Peeled] is the wall with every leaf replaced by
   its predecessor, quoted under the coordinate, when [peel] is requested
   and every leaf exposes suc or a nonzero literal. The walk stops at the
   first leaf that rules out both. *)
let nat_walls (engine : Operands.engine) st literal peel size sides =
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

(* Agda's compData pushes a composition at Nat through a common
   constructor. A closed numeral is a literal here, so read a nonzero
   literal base or wall as the successor of its predecessor. Return a
   literal base when every wall reads the same literal. Otherwise open
   the wall at a fresh coordinate, above every live capture and the face,
   and read each leaf of its partial unions at a fresh proof. When every
   leaf exposes suc, keep the unions and the original extent and compose
   their predecessors over the predecessor of the base. *)
let compose_successors (engine : Operands.engine) st id level type_ face sides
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
      when Specialization.literal_walls engine st size face sides literal ->
        base
    | (Peeled _ | Mixed_walls), _ -> stuck ()

(* On the total face primHComp returns the final wall. At function
   types it composes pointwise. Paths, numerals and inductive
   products have separate rules above. *)
let composition (engine : Operands.engine) st id (names : Term.kan_names) level
    type_ face sides base rest arguments =
  Term.tick st;
  let face = engine.force st face in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one -> final_wall engine st names sides rest
  | _ -> (
      let type_ = engine.force st type_ in
      match type_ with
      | Term.VPi (binder, domain, codomain) ->
          compose_functions engine st id names level type_ binder domain
            codomain face sides base rest arguments
      | Term.VDef
          (p, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp l ])
        when p = st.Term.faces.path && st.faces.path_elim >= 0
             && st.faces.union >= 0 -> (
          let right = Operands.force_operand st y in
          let left = Operands.force_operand st x in
          let family = Operands.force_operand st family in
          let level = Operands.force_operand st l in
          match rest with
          | [] -> Interval.interval_stuck id arguments [ face; type_ ]
          | point :: rest ->
              engine.apply_all st
                (compose_path_at engine st id names ~level ~family ~left ~right
                   ~point face sides base)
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
            ProductCompositions.product engine st head params face sides base
          in
          st.depth <- st.depth - 1;
          match result with
          | Some value -> value
          | None -> Interval.interval_stuck id arguments [ face; type_ ])
      | _ -> Interval.interval_stuck id arguments [ face; type_ ])

(* [primComp {ℓ} A {φ} u a] is [u i1 1=1] where [φ] is [i1]. Otherwise it is
   upstream's [mkComp]:
     hcomp {ℓ i1} {A i1} {φ} (λ i o → forward i (u i o)) (forward i0 a)
     where forward r x = transp {λ i → ℓ (i ∨ r)} (λ i → A (i ∨ r)) r x.
   Decision 0621 records the rule. *)
let heterogeneous_composition (engine : Operands.engine) st ~transport
    ~composition (names : Term.kan_names) level family face sides base rest =
  Term.tick st;
  let face = engine.force st face in
  let one = names.Term.endpoints.one in
  match Interval.interval_endpoint st face with
  | Some Term.Interval_one -> final_wall engine st names sides rest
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
