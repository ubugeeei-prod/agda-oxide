module Operands = Eval_operands
module ReductionRules = Eval_reduction_rules

(* A rewrite can wait on an argument before the head has enough
   arguments to run its clauses. Resume only a plain binding prefix.
   A split already blocked on its scrutinee must keep its blocker. *)
let awaiting_argument st id spine =
  let rec pending tree spine =
    match (tree, spine) with
    | Term.Bind _, [] -> true
    | Term.Bind next, Term.EApp _ :: rest ->
        Term.tick st;
        pending next rest
    | _ -> false
  in
  id >= 0
  && Term.rewrite_rules_for st id <> []
  &&
  match (Term.global st id).definition with
  | Term.Function { tree = Some tree; _ } -> pending tree spine
  | _ -> false

let plain_spine st =
  List.for_all (function
    | Term.EApp _ ->
        Term.tick st;
        true
    | Term.EProj _ -> false)

let rec has_endpoint zero one = function
  | [] -> false
  | Term.VDef (head, []) :: _ when head = zero || head = one -> true
  | _ :: rest -> has_endpoint zero one rest

(* A syntactic Pi consumes an ordinary argument, even if that argument is
   an interval endpoint. Do not instantiate a dependent field type merely
   to rediscover this. Its earlier projections can evaluate the record
   again, including this same partially applied field. *)
let rec may_select zero one type_ arguments =
  match (type_, arguments) with
  | Term.Pi (_, _, body), _ :: rest -> may_select zero one body rest
  | _ -> has_endpoint zero one arguments

(* A call of a definition by copatterns waits for a projection. Checking
   the boundary of its path fields runs that projection, so the call must
   not answer with the endpoint that the check expects. *)
let rec by_copatterns = function
  | Term.Copattern _ -> true
  | Term.Bind rest | Term.Bound (_, rest) -> by_copatterns rest
  | Term.Split { branches; _ } ->
      Iarray.exists
        (function Some (_, tree) -> by_copatterns tree | None -> false)
        branches
  | Term.Split_literal { cases; fallback; _ } ->
      by_copatterns fallback
      || Iarray.exists (fun (_, tree) -> by_copatterns tree) cases
  | Term.Body _ | Term.Unreachable -> false

(* Upstream's [reduceIApply]. A clause binds a path coordinate beyond the
   arguments of a path type. At [i0] or [i1] the call is that endpoint of
   the type, applied to the remaining arguments, whatever argument its
   clauses wait for. The clauses were checked against both endpoints. A
   coordinate substituted after the call was opened at an interior point
   otherwise stays stuck on a later argument. Only arguments that already
   are endpoints are considered, so other stuck calls do not read the type. *)
let[@inline never] path_endpoint (engine : Operands.engine) st id arguments =
  let faces = st.Term.faces in
  let names = faces.endpoints in
  let rec walk type_ = function
    | [] -> Null
    | argument :: rest -> (
        match engine.force st type_ with
        | Term.VPi (_, _, closure) ->
            walk (engine.instantiate st closure argument) rest
        | Term.VDef
            (path, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp _ ])
          when path = faces.path -> (
            match argument with
            | Term.VDef (head, []) when head = names.zero ->
                This (engine.apply_all st (Operands.force_operand st x) rest)
            | Term.VDef (head, []) when head = names.one ->
                This (engine.apply_all st (Operands.force_operand st y) rest)
            | _ ->
                walk
                  (engine.apply st (Operands.force_operand st family) argument)
                  rest)
        | _ -> Null)
  in
  let global = Term.global st id in
  match global.Term.definition with
  | Term.Function { Term.tree = Some tree; _ }
    when may_select names.zero names.one global.type_ arguments
         && (not st.scope.reading_endpoint)
         && not (by_copatterns tree) -> (
      (* Evaluating the type can meet other stuck calls at endpoints,
         including calls of this definition. Those stay stuck. *)
      Term.tick st;
      st.scope.reading_endpoint <- true;
      match walk global.Term.type_value arguments with
      | result ->
          st.scope.reading_endpoint <- false;
          result
      | exception error ->
          st.scope.reading_endpoint <- false;
          raise error)
  | _ -> Null

let rewrite (engine : Operands.engine) st id arguments stuck =
  match Term.rewrite_rules_for st id with
  | [] -> stuck
  | rules ->
      ReductionRules.try_rewrite engine st arguments (List.length arguments)
        stuck Term.rigid rules

(* An application that its definition leaves stuck, which rewrite rules for
   its head may still reduce, as in Agda's [rewrite]: when a rule matches,
   its right-hand side replaces the arguments it consumes. *)
let[@inline] stuck_run (engine : Operands.engine) st id arguments stuck =
  let faces = st.Term.faces in
  match
    if
      faces.path >= 0 && id >= 0
      && has_endpoint faces.endpoints.zero faces.endpoints.one arguments
    then path_endpoint engine st id arguments
    else Null
  with
  | This value -> value
  | Null ->
      if Operands.rewriting_active st then rewrite engine st id arguments stuck
      else stuck
