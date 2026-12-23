(* An instance that search found stands in the clause as the term the search
   found, as in Agda's clause: the solution's value has already unfolded it,
   which would hide the call to the instance and its fields. *)
let rec occurs (e : Session.state) = function
  | Term.Meta meta -> Session.Ids.mem e.session.instance_terms meta
  | Term.App (fn, argument) -> occurs e fn || occurs e argument
  | Term.Lam (_, body) | Term.Proj (body, _, _) -> occurs e body
  | Term.Pi (_, domain, body) -> occurs e domain || occurs e body
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      occurs e level
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

(* [fuel] bounds the instances found within other instances. *)
let rec replace (e : Session.state) fuel term =
  let replace_all = replace e fuel in
  match term with
  | Term.Meta _ | Term.App _ -> replace_application e fuel term
  | Term.Lam (binder, body) -> Term.Lam (binder, replace_all body)
  | Term.Pi (binder, domain, body) ->
      Term.Pi (binder, replace_all domain, replace_all body)
  | Term.Proj (record, field, projection) ->
      Term.Proj (replace_all record, field, projection)
  | Term.Sort (Term.Universe level) ->
      Term.Sort (Term.Universe (replace_all level))
  | Term.Sort (Term.Proposition level) ->
      Term.Sort (Term.Proposition (replace_all level))
  | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (replace_all level))
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      term

and replace_application e fuel term =
  let head, arguments = Term.spine_view [] term in
  let arguments = List.map (replace e fuel) arguments in
  let apply = List.fold_left (fun fn argument -> Term.App (fn, argument)) in
  match head with
  | Term.Meta meta when fuel > 0 -> (
      match Session.Ids.find_opt e.session.instance_terms meta with
      | Some (count, found) when List.length arguments >= count ->
          Term.tick e.core;
          let given = Array.of_list (Context.take count arguments) in
          let instance = Termination_inline.substitute count given found in
          apply (replace e (fuel - 1) instance) (Context.drop count arguments)
      | _ -> apply head arguments)
  | Term.Meta _ -> apply head arguments
  | head -> apply (replace e fuel head) arguments

(* The term with each instance as search found it. *)
let restore (e : Session.state) term =
  if Session.Ids.length e.session.instance_terms = 0 || not (occurs e term) then
    term
  else replace e 64 term
