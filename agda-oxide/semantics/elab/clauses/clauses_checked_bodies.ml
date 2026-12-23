(* A leaf that cannot reuse a clause's checked body. It checks the body
   again under its own refinement, as before decision 1351. *)
exception Unmatched

(* Apply [replace], given the number of binders around it, to each part of a
   term. An unchanged term is shared. *)
let map_parts replace depth term =
  match term with
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      term
  | Term.Lam (binder, body) ->
      let binder' = Term.map_binder_terms (replace depth) binder
      and body' = replace (depth + 1) body in
      if binder' == binder && body' == body then term
      else Term.Lam (binder', body')
  | Term.Pi (binder, domain, body) ->
      let binder' = Term.map_binder_terms (replace depth) binder
      and domain' = replace depth domain
      and body' = replace (depth + 1) body in
      if binder' == binder && domain' == domain && body' == body then term
      else Term.Pi (binder', domain', body')
  | Term.App (fn, argument) ->
      let fn' = replace depth fn and argument' = replace depth argument in
      if fn' == fn && argument' == argument then term
      else Term.App (fn', argument')
  | Term.Proj (record, field, projection) ->
      let record' = replace depth record in
      if record' == record then term else Term.Proj (record', field, projection)
  | Term.Sort (Term.Universe level) ->
      let level' = replace depth level in
      if level' == level then term else Term.Sort (Term.Universe level')
  | Term.Sort (Term.Proposition level) ->
      let level' = replace depth level in
      if level' == level then term else Term.Sort (Term.Proposition level')
  | Term.Sort (Term.Strict level) ->
      let level' = replace depth level in
      if level' == level then term else Term.Sort (Term.Strict level')

let shift amount term =
  let rec shift_from cutoff = function
    | Term.Var index when index >= cutoff -> Term.Var (index + amount)
    | term -> map_parts shift_from cutoff term
  in
  shift_from 0 term

(* Replace the variables of a term over [count] outer slots, where
   [image slot] is the replacement for [slot] over the outer context of
   the result. A negative slot is a rigid placeholder outside every
   context, such as the one quotation gives an escaping variable. Bound
   variables are kept and replacements move under them. An unchanged
   subterm is shared. *)
let substitute_slots ?(depth = 0) count (image : int -> Term.term) term =
  let rec substitute depth = function
    | Term.Var index when index >= depth ->
        let replacement = image (count - 1 - (index - depth)) in
        if depth = 0 then replacement else shift depth replacement
    | term -> map_parts substitute depth term
  in
  substitute depth term

(* The slots of the arguments of a checked clause with those of the leaf's
   arguments at the same place, and how many more arguments the leaf has. *)
let argument_slots (p : Session.problem) (checked : Session.checked_clause) =
  let rec drop count list =
    match list with
    | _ when count = 0 -> list
    | [] -> raise Unmatched
    | _ :: rest -> drop (count - 1) rest
  in
  (* The arguments of the clause correspond in telescope order. *)
  let arguments exposed =
    drop checked.checked_base_exposed (List.rev exposed)
  in
  let rec zip slots own_arguments leaf_arguments =
    match (own_arguments, leaf_arguments) with
    | [], rest -> (List.rev slots, List.length rest)
    | (own : Session.exposed) :: own_rest, (at : Session.exposed) :: leaf_rest
      when own.exposed_visibility = at.exposed_visibility ->
        zip ((own.exposed_slot, at.exposed_slot) :: slots) own_rest leaf_rest
    | _ -> raise Unmatched
  in
  zip [] (arguments checked.checked_exposed) (arguments p.exposed)

(* The slots of the pattern variables of a checked clause with those that the
   leaf binds for the same variables. *)
let variable_slots (checked : Session.checked_clause) ~own_level ~level
    row_bindings =
  let slots (own : Session.binding) (binding : Session.binding) =
    if
      binding.token = own.token
      && String.equal binding.name own.name
      && own.slot >= 0 && own.slot < own_level && binding.slot >= 0
      && binding.slot < level
    then Some (own.slot, binding.slot)
    else None
  in
  List.filter_map
    (fun own -> List.find_map (slots own) row_bindings)
    checked.checked_bindings

(* The variables that the patterns of a checked clause bind, as terms over
   the leaf. *)
type matching = {
  core : Term.t;
  (* The size of the leaf's context. *)
  level : int;
  (* Whether each slot of the clause is a variable. *)
  is_bound : bool array;
  images : Term.term or_null array;
  matches_paths : bool;
}

(* Record the image of a variable, unless it has one. *)
let set_image m slot image =
  match m.images.(slot) with
  | This _ -> ()
  | Null -> m.images.(slot) <- This (image ())

(* Match a value of the clause against the leaf's value at the same place. *)
let rec match_value m own value =
  let core = m.core in
  Term.tick core;
  match Eval.force core own with
  | Term.VRigid (slot, [])
    when slot >= 0 && slot < Array.length m.is_bound && m.is_bound.(slot) ->
      set_image m slot (fun () -> Eval.quote core m.level value)
  | Term.VCon (id, fields) -> (
      match Eval.force core value with
      | Term.VCon (other, at) when id = other -> match_fields m fields at
      | _ -> ())
  | Term.VDef _ as path when m.matches_paths -> (
      match Eval.path_constructor core path with
      | None -> ()
      | Some (id, fields, _) -> (
          match Eval.path_constructor core (Eval.force core value) with
          | Some (other, at, _) when id = other -> match_fields m fields at
          | _ -> ()))
  | _ -> ()

and match_fields m fields at =
  if List.compare_lengths fields at = 0 then
    List.iter2
      (fun field value ->
        let own = Eval.force_operand m.core field in
        let value = Eval.force_operand m.core value in
        match_value m own value)
      fields at

let variable m slot = Term.Var (m.level - 1 - slot)

(* Match each argument of the clause, [own_values], against the leaf's
   argument at the paired slot. *)
let match_arguments m own_values values =
  List.iter (fun (own_slot, slot) ->
      match Eval.force m.core own_values.(own_slot) with
      | Term.VRigid (bound, [])
        when bound >= 0 && bound < Array.length m.images && m.is_bound.(bound)
        ->
          set_image m bound (fun () -> variable m slot)
      | own -> match_value m own values.(slot))

(* The image that matching gave a pattern variable. *)
let matched_image m slot =
  if slot < 0 then variable m slot
  else match m.images.(slot) with This term -> term | Null -> raise Unmatched

(* The term over the leaf for each slot of the clause. The [slots] with a
   slot of the leaf stand for it, a variable for its matched image, and a
   defined slot for its value. *)
let slot_images m own_values slots =
  let count = Array.length m.images in
  let images = Array.make count Null in
  List.iter (fun (own, slot) -> images.(own) <- This (variable m slot)) slots;
  fun slot ->
    if slot < 0 then variable m slot
    else
      match images.(slot) with
      | This term -> term
      | Null ->
          let term =
            if m.is_bound.(slot) then matched_image m slot
            else
              substitute_slots count (matched_image m)
                (Eval.quote m.core count own_values.(slot))
          in
          images.(slot) <- This term;
          term

(* Replace the slots of a checked tree without further splits. *)
let rec instantiate_tree count image depth = function
  | Term.Body term -> Term.Body (substitute_slots ~depth count image term)
  | Term.Bound (term, rest) ->
      Term.Bound
        ( substitute_slots ~depth count image term,
          instantiate_tree count image (depth + 1) rest )
  | Term.Unreachable -> Term.Unreachable
  | _ -> raise Unmatched

(* The checked body of a clause, instantiated at a case-tree leaf with
   context [leaf] that reached the clause. The leaf refines the clause's
   own patterns, so matching the clause's argument values against the
   leaf's determines each pattern variable. Every argument and the target
   are compared after the substitution, which guards dotted and forced
   positions. Raises [Unmatched] when the leaf does not determine one. *)
let instantiate_checked (e : Session.state) (p : Session.problem)
    (leaf : Session.ctx) ~expected ~row_bindings
    (checked : Session.checked_clause) =
  let core = e.core in
  let own = checked.checked_ctx in
  let own_level = own.Context.level and level = leaf.Context.level in
  let base = checked.checked_base in
  if level < base || own_level < base then raise Unmatched;
  let own_values = Array.of_list (Eval.rev_values core own.Context.env [])
  and is_bound = Array.of_list (List.rev own.Context.bound)
  and values = Array.of_list (Eval.rev_values core leaf.Context.env []) in
  let arguments, forwarded = argument_slots p checked in
  let arguments = List.init base (fun slot -> (slot, slot)) @ arguments in
  let matching =
    {
      core;
      level;
      is_bound;
      images = Array.make own_level Null;
      matches_paths = p.boundaries <> [];
    }
  in
  match_arguments matching own_values values arguments;
  (* An argument is the leaf's own argument slot, and a pattern variable
     the leaf's slot for the same variable, as when the leaf checked the
     body. The comparisons below confirm both. *)
  let slots =
    arguments @ variable_slots checked ~own_level ~level row_bindings
  in
  let image = slot_images matching own_values slots in
  let require_equal quote own value =
    let own =
      Eval.eval core leaf.Context.env
        (substitute_slots own_level image (quote core own_level own))
    in
    if not (Unify.convertible core level own value) then raise Unmatched
  in
  (* A defined slot's value never mentions the slot itself. *)
  List.iter
    (fun (own_slot, slot) ->
      require_equal Eval.quote own_values.(own_slot) values.(slot))
    slots;
  (* Preserve family applications while substituting into the target. *)
  let quote_target =
    if core.faces.path < 0 then Eval.quote_signature else Eval.quote
  in
  require_equal quote_target checked.checked_target expected;
  (instantiate_tree own_level image 0 checked.checked_tree, forwarded)
