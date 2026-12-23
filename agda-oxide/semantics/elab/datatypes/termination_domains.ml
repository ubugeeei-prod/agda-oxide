module Compare = Termination_compare

(* The types of a clause's variables, by level. Only the types that some
   comparison reads are kept. *)
type types = (int * Term.value) list

(* An indexed pattern may bind a field already fixed by its target. Sizes
   additionally need the types of variables bounded by [Size< u]. *)
let remember (e : Session.state) (matrix : Compare.matrix) level domain types =
  let keeps =
    matrix.sized
    ||
    match domain with
    | Term.VDef (id, _) -> (
        id = e.core.faces.path
        ||
        match Session.datatype_of e id with
        | Some info -> info.Term.indices > 0
        | None -> false)
    | _ -> false
  in
  if keeps then (level, domain) :: types else types

(* Only another Pi can supply a domain or introduce an eta argument. An
   applied datatype stays a datatype under every branch refinement. Look
   through at most one saturated alias with no splits, so a type such as
   [GroupEquiv G H] need not evaluate its group arguments. *)
let is_datatype core body =
  let rec head ~alias count = function
    | Term.App (fn, _) when count < 32 -> head ~alias (count + 1) fn
    | Term.Def id when id >= 0 -> (
        let entry = Term.global core id in
        match entry.Term.definition with
        | Term.Datatype _ -> true
        | Term.Function { Term.tree = Some tree; builtin = None; _ }
          when alias && not entry.sealed ->
            alias_body count tree
        | _ -> false)
    | _ -> false
  and alias_body count = function
    | Term.Bind tree when count > 0 -> alias_body (count - 1) tree
    | Term.Body result when count = 0 -> head ~alias:false 0 result
    | _ -> false
  in
  core.Term.faces.path >= 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && head ~alias:true 0 body

(* Bind one more parameter, at level [size], of a function of the type
   [remaining]. Answers what is left of the type. *)
let bind_parameter (e : Session.state) matrix remaining types size =
  let core = e.core in
  match Option.map (Eval.force core) remaining with
  | Some (Term.VPi (_, domain, closure)) ->
      let types = remember e matrix size domain types in
      let remaining =
        if is_datatype core closure.Term.body then None
        else Some (Eval.instantiate core closure (Term.VRigid (size, [])))
      in
      (remaining, types)
  | _ -> (None, types)

(* Outside size and path checking, the initial domains are used only to
   recover fields of indexed constructors. Reopen the original telescope on
   demand, before applying this branch's index refinements. *)
let initial_type (e : Session.state) matrix caller slot =
  let core = e.core in
  let rec find remaining size =
    match remaining with
    | None -> None
    | Some type_ when size = slot -> (
        match Eval.force core type_ with
        | Term.VPi (_, domain, _) ->
            List.assoc_opt slot (remember e matrix size domain [])
        | _ -> None)
    | _ -> find (fst (bind_parameter e matrix remaining [] size)) (size + 1)
  in
  if slot < 0 then None
  else find (Some (Term.global core caller).Term.type_value) 0

(* What the equation of an index of the constructor's target with the same
   index of the matched variable solves. The fields are the levels from
   [size] up to [limit]. *)
let index_alias (e : Session.state) (matrix : Compare.matrix) ~size ~limit
    aliases target index =
  let core = e.core in
  let is_free level = not (List.mem_assoc level aliases) in
  let is_earlier_variable = function
    | Term.VRigid (prior, []) -> prior < size
    | _ -> false
  in
  let mentions level value =
    Term.free_in (limit - 1 - level) (Eval.quote core limit value)
  in
  match (Eval.force core target, Eval.force core index) with
  | Term.VRigid (level, []), solution
    when level >= size && is_free level
         && (matrix.sized || is_earlier_variable solution) ->
      Some (level, index)
  (* A variable already in scope that an index equation solves by a term that
     is no pattern, such as [∞], is that term: a dot pattern, which Agda's
     [compareVar] cannot see a variable below. The case tree keeps only
     pattern-like solutions. *)
  | (Term.VDef (id, _) as solution), Term.VRigid (level, [])
    when matrix.sized
         && id <> matrix.sizes.successor
         && is_free level
         && not (mentions level solution) ->
      Some (level, solution)
  | _ -> None

(* The types of the fields of [constructor] when it matches a variable of
   type [type_], read in [env]: the fields are the variables from level
   [size] on. A field that is an index of the constructor's target is solved
   by the matched variable's index, as unification solves it: [suc {i} j n]
   against [Nat k] gives [i = k]. Answers those solutions as well. *)
let bind_fields (e : Session.state) matrix data constructor type_ env size count
    types =
  let core = e.core in
  let info = Option.get (Session.datatype_of e data) in
  let split_arguments spine =
    let arguments = Session.arguments_of_spine e spine in
    let is_parameter position _ = position < info.Term.parameters in
    ( List.filteri is_parameter arguments,
      List.filteri
        (fun position argument -> not (is_parameter position argument))
        arguments )
  in
  let rec bind index type_ types =
    Term.tick core;
    match Eval.force core type_ with
    | Term.VPi (_, domain, closure) when index < count ->
        let level = size + index in
        bind (index + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
          (remember e matrix level domain types)
    | target -> (types, target)
  in
  match Eval.force core (Eval.eval core env (Eval.quote core size type_)) with
  | Term.VDef (id, spine) when id = data ->
      let parameters, indices = split_arguments spine in
      let field_telescope =
        List.fold_left (Session.instantiate_pi e)
          (Term.global core constructor).Term.type_value parameters
      in
      let types, target = bind 0 field_telescope types in
      let target_indices =
        match target with
        | Term.VDef (_, spine) -> snd (split_arguments spine)
        | _ -> raise (Term.Internal "constructor target")
      in
      let aliases =
        List.fold_left2
          (fun aliases target index ->
            match
              index_alias e matrix ~size ~limit:(size + count) aliases target
                index
            with
            | Some alias -> alias :: aliases
            | None -> aliases)
          [] target_indices indices
      in
      (types, aliases)
  | _ -> (types, [])
