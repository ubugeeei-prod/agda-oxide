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

let rigid_index e ~level ~depth value =
  let st = e.Session.core and fuel = ref 64 in
  let rec contains n v =
    Term.tick st;
    decr fuel;
    !fuel >= 0
    &&
    match Eval.force st v with
    | Term.VPi (_, domain, body) ->
        contains n domain
        || contains (n + 1) (Eval.instantiate st body (Term.VRigid (n, [])))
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
        | Term.Def id when closed_index st id -> (
            match Eval.force st (Eval.force_operand st arg) with
            | Term.VRigid (slot, []) -> slot >= level && slot < depth
            | _ -> false)
        | Term.Sort (Term.Universe _) -> contains n (Eval.force_operand st arg)
        | _ -> false)
        || arguments n body rest
    | _ -> false
  in
  contains depth value
