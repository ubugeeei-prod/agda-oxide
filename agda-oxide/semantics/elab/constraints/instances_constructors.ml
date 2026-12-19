(* Count only explicit arguments. Constructor parameters are hidden,
   and implicit fields may be supplied or inserted. Every written explicit
   operand and every remaining explicit domain needs a separate field. *)
let written st (obligation : Session.constructor_obligation) =
  match obligation.constructor_operands with
  | Session.Written_constructor { operands; _ } ->
      List.fold_left
        (fun count (operand : Session.constructor_operand) ->
          Term.tick st;
          if operand.constructor_visibility = Term.Explicit then count + 1
          else count)
        0 operands
  | _ -> 0

let reject_incompatible e constructors =
  List.iter
    (fun (meta, (obligation : Session.constructor_obligation)) ->
      Term.tick e.Session.core;
      if Term.meta_solved e.core meta then
        let remaining, result = Metas.constructor_result e obligation in
        match result with
        | Term.VDef (data, _) when data >= 0 -> (
            match (Term.global e.core data).Term.definition with
            (* A rigid primitive or postulate cannot own a data constructor.
               A computed head can still become a datatype. *)
            | Term.Axiom | Term.Primitive (Term.Text_type _) ->
                raise Term.Mismatch
            | Term.Datatype _ ->
                let required = remaining + written e.core obligation in
                let owns id =
                  Term.tick e.core;
                  let info = Session.constructor_of e id in
                  info.Term.datatype = data && info.fields >= required
                in
                let candidates =
                  match obligation.constructor_operands with
                  | Session.Written_constructor { trial_candidates; _ } ->
                      trial_candidates
                  | _ -> obligation.constructor_candidates
                in
                if not (List.exists owns candidates) then raise Term.Mismatch
            | _ -> ())
        (* A type parameter cannot own a constructor. The signature's
           designated frozen metavariables stand for type parameters too. *)
        | Term.VRigid (level, [])
          when level >= 0 && level < obligation.constructor_ctx.level ->
            raise Term.Mismatch
        | Term.VFlex (meta, _) when Instances_candidates.rigid_blocker e meta ->
            raise Term.Mismatch
        | _ -> ())
    constructors

(* A trial parameter outside a family cannot contain its fresh index.
   Follow relevant type arguments of rigid datatypes, including a
   function type stored as a parameter. An erased index still affects
   conversion. Leave projections, computations and eta indices open. *)
let closed_index st id =
  id >= 0
  &&
  match Term.global st id with
  | {
   definition = Term.Datatype { defined = true; record = false; _ };
   type_ = Term.Sort (Term.Universe _);
   _;
  } ->
      true
  | _ -> false

let rec relevant st n = function
  | Term.Pi (_, _, body) when n > 0 ->
      Term.tick st;
      relevant st (n - 1) body
  | Term.Pi (binder, Term.Def domain, Term.Sort (Term.Universe _)) ->
      (not (binder.irrelevant || binder.erased)) && closed_index st domain
  | _ -> false

(* In (x : A .carrier) → F x .carrier the projected result still
   depends on x. Require a relevant function on an abstract type
   and a genuine projection into a universe. *)
let projected_index (e : Session.state) (ctx : Context.t) ~depth family arg proj
    =
  let st = e.core in
  family >= 0 && family < ctx.level
  && (not (Eval.rewriting_active st))
  &&
  match
    (Eval.force st (Context.slot_type ctx family), Eval.force_operand st arg)
  with
  | Term.VPi (binder, domain, _), Term.VRigid (i, [])
    when i >= ctx.level && i < depth && not (binder.irrelevant || binder.erased)
    -> (
      (match Eval.force st domain with
      | Term.VRigid (v, [ Term.EProj _ ]) -> v >= 0 && v < ctx.level
      | _ -> false)
      &&
      match
        Session.spine_type e
          (Context.slot_type ctx family)
          (Term.VRigid (family, []))
          [ Term.EApp arg; proj ]
      with
      | Some (Term.VSort (Term.VUniverse _)) -> true
      | _ -> false)
  | _ -> false

let rigid_index e ctx ~depth value =
  let level = ctx.Context.level in
  let st = e.Session.core and fuel = ref 64 in
  let endpoint v =
    match Eval.force st v with
    | Term.VRigid (slot, []) -> slot >= level && slot < depth
    | _ -> false
  in
  (* A rigid call on a closed data index remains stuck under the
     binder. Only inspect relevant, nondependent arguments. *)
  let rec path_endpoint v =
    decr fuel;
    Term.tick st;
    !fuel >= 0
    &&
    match Eval.force st v with
    | Term.VBlocked (id, spine, blocker)
      when id >= 0 && blocker = Term.rigid
           && List.compare_length_with spine 8 <= 0 ->
        let rec arguments ty spine =
          match (ty, spine) with
          | Term.Pi (b, Term.Def data, rest), Term.EApp arg :: more
            when closed_index st data && not (b.irrelevant || b.erased) ->
              path_endpoint (Eval.force_operand st arg) || arguments rest more
          | _ -> false
        in
        arguments (Term.global st id).type_ (List.rev spine)
    | v -> endpoint v
  in
  (* A path in an abstract type cannot lose an applied function
     variable by record eta. The escaping head is itself the index. *)
  let applied_index v =
    match Eval.force st v with
    | Term.VRigid (i, [ Term.EApp _ ]) -> i >= level && i < depth
    | _ -> false
  in
  let path n v =
    match Session.path_type e v with
    | Some (_, family, x, y) -> (
        match Eval.force st family with
        | Term.VLam (_, closure) -> (
            match
              Eval.force st (Eval.instantiate st closure (Term.VRigid (n, [])))
            with
            | Term.VRigid (i, []) when i >= 0 && i < level ->
                applied_index x || applied_index y
            | Term.VDef (id, []) when closed_index st id ->
                path_endpoint x || path_endpoint y
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let rec contains n v =
    Term.tick st;
    decr fuel;
    !fuel >= 0
    &&
    match Eval.force st v with
    | Term.VPi (_, domain, body) ->
        contains n domain
        || contains (n + 1) (Eval.instantiate st body (Term.VRigid (n, [])))
    | Term.VRigid (family, [ (Term.EProj _ as proj); Term.EApp arg ]) ->
        projected_index e ctx ~depth family arg proj
    | Term.VDef _ when path n v -> true
    | Term.VDef (id, spine) when id >= 0 -> (
        match Session.datatype_of e id with
        | Some { defined = true; _ } ->
            let rec order args = function
              | [] -> arguments n (Term.global st id).type_ args
              | Term.EApp arg :: rest when !fuel > 0 ->
                  Term.tick st;
                  decr fuel;
                  order (arg :: args) rest
              | _ -> false
            in
            order [] spine
        | _ -> false)
    | _ -> false
  and arguments n ty args =
    match (ty, args) with
    | Term.Pi (binder, domain, body), arg :: rest ->
        Term.tick st;
        ((not binder.irrelevant)
        &&
        match domain with
        | Term.Def id when closed_index st id ->
            endpoint (Eval.force_operand st arg)
        | Term.Sort (Term.Universe _) -> contains n (Eval.force_operand st arg)
        | _ -> false)
        || arguments n body rest
    | _ -> false
  in
  contains depth value
