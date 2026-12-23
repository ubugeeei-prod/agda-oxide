let[@zero_alloc strict] rec group_member (id : int) (functions @ local) =
  match functions with
  | [] -> false
  | (other, _, _, _) :: rest -> other = id || group_member id rest

let first_member functions =
  List.fold_left (fun first (id, _, _, _) -> min first id) max_int functions

(* Only a group reference or a metavariable can expose a recursive call.
   Scan applications from the last argument to the head, so a long chain of
   applications stays in tail position. *)
let[@zero_alloc strict] rec may_call (functions @ local) (term @ local) =
  match term with
  | Term.Def id -> group_member id functions
  | Term.Meta _ -> true
  | Term.App (fn, argument) ->
      may_call functions argument || may_call functions fn
  | Term.Pi (_, domain, body) ->
      may_call functions domain || may_call functions body
  | Term.Lam (_, body)
  | Term.Proj (body, _, _)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      may_call functions body
  | Term.Var _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

external make_slots : int -> Term.value -> Term.value array @ local @@ portable
  = "%makearray_dynamic"

let environment_slots core size env = exclave_
  let slots = make_slots size (Term.VDef (Term.erased, [])) in
  let rec fill (slots @ local) index = function
    | [] -> ()
    | value :: rest ->
        let value = Eval.force_operand core value in
        slots.(index) <- value;
        fill slots (index + 1) rest
  in
  fill slots 0 env;
  slots

let refresh_environment core size env =
  let slots = environment_slots core size env in
  let[@tail_mod_cons] rec refresh (slots @ local) = function
    | [] -> []
    | value :: rest ->
        let value = Eval.force_operand core value in
        let value =
          match value with
          | Term.VRigid (level, []) ->
              Term.tick core;
              slots.(size - 1 - level)
          | _ -> Eval.eval core env (Eval.quote core size value)
        in
        { Term.operand_raw = value } :: refresh slots rest
  in
  refresh slots env [@nontail]

(* Without K, a parameter counts for structural descent only when its type,
   under its own arguments, is a datatype or a record type (Agda's [setMasks],
   issue #1023). Matching at another type can make a value smaller only
   through an equation such as [WOne ≡ X], which K would be needed to trust.
   A parameter after the declared telescope, such as one bound by a lambda
   in the body, is never structural. *)
let structural_parameters e type_ =
  let core = e.Session.core in
  let rec target level type_ =
    match Eval.force core type_ with
    | Term.VPi (_, _, closure) ->
        target (level + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
    | Term.VDef (id, _) as type_ -> (
        (* Agda's setMasks uses telViewPath on each argument type.
           A function returning a path can therefore carry a structural
           argument through a lifted local definition. *)
        match Session.path_type e type_ with
        | Some (_, family, _, _) ->
            Term.tick core;
            target (level + 1)
              (Eval.apply core family (Term.VRigid (level, [])))
        | None -> (
            (* Agda represents I as a datatype. Here a lifted line
               variable has a primitive domain. Keep its column for
               comparing a nullary point through the local call. *)
            match (Term.global core id).Term.definition with
            | Term.Datatype _ | Term.Primitive Term.Interval_type -> true
            | _ -> Option.is_some (Sizes.size_type e type_)))
    | _ -> false
  in
  (* A saturated, non-rewriting datatype is structural before and after
     evaluating its indices. Use the original identity environment for the
     remaining binders, as successive instantiations would. *)
  let rec datatype count = function
    | Term.App (fn, _) when count < 32 -> datatype (count + 1) fn
    | Term.Def id when id >= 0 -> (
        match (Term.global core id).Term.definition with
        | Term.Datatype info -> info.parameters + info.indices = count
        | _ -> false)
    | _ -> false
  in
  let plain =
    core.faces.path < 0
    && core.call_inference = Term.Unique
    && core.operand_capture = None
    && (not core.scope.reading_line)
    && (not core.scope.reading_endpoint)
    && not (Eval.rewriting_active core)
  in
  let rec telescope level type_ =
    Term.tick core;
    match Eval.force core type_ with
    | Term.VPi (_, domain, closure) ->
        target level domain :: more level closure.Term.env closure.body
    | value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Keep the column aligned, but never count the interval as descent. *)
            false
            :: telescope (level + 1)
                 (Eval.apply core family (Term.VRigid (level, [])))
        | None -> [])
  and more level env body =
    let x = Term.VRigid (level, []) in
    match body with
    | Term.Pi (_, domain, rest) when plain && datatype 0 domain ->
        Term.tick core;
        true :: more (level + 1) ({ Term.operand_raw = x } :: env) rest
    | _ -> telescope (level + 1) (Eval.instantiate_body core env body x)
  in
  Array.of_list (telescope 0 type_)

(* Forced constructor fields as already evaluated lazy values. *)
let[@tail_mod_cons] rec lazy_fields core = function
  | [] -> []
  | field :: more ->
      Lazy.from_val (Eval.force_operand core field) :: lazy_fields core more

(* The fields of a neutral value of an eta record, last first: a split on it
   projects. *)
let projected_fields core (info : Term.datatype) value =
  let fields = ref [] in
  Array.iteri
    (fun field projection ->
      let operand_raw = Eval.project core value field projection in
      fields := { Term.operand_raw } :: !fields)
    info.projections;
  !fields
