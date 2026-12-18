(* Agda's [eligibleForProjectionLike] requires a datatype, record or
   postulate applied to exactly the preceding arguments in order. *)
let projection_like_candidate (e : Session.state) id =
  let rec principal count index = function
    | Term.App (fn, Term.Var i) when index < count && index = i ->
        Term.tick e.core;
        principal count (index + 1) fn
    | Term.Def head when index = count && head >= 0 -> (
        match (Term.global e.core head).Term.definition with
        | Term.Datatype _ | Term.Axiom -> true
        | _ -> false)
    | _ -> false
  in
  let rec candidate count = function
    | Term.Pi (_, domain, body) ->
        (count > 0 && principal count 0 domain) || candidate (count + 1) body
    | _ -> false
  in
  Options.projection_like e.Session.options
  && (not (Session.Ids.mem e.session.not_projection_like id))
  && candidate 0 (Term.global e.core id).Term.type_

(* Eta expansion leaves the head neutral when the case tree needs to
   inspect precisely the fresh argument. A split on a captured value
   could reduce instead, changing the pattern and its bindings. *)
let function_pattern core id spine =
  let rec split index spine tree =
    Term.tick core;
    match (spine, tree) with
    | _ :: rest, Term.Bind next -> split (index + 1) rest next
    | [], Term.Bind (Term.Split { slot; data; _ }) ->
        slot = index && not (Term.eta_record core data)
    | _ -> false
  in
  match (Term.global core id).Term.definition with
  | Term.Axiom -> true
  | Term.Function { tree = Some tree; builtin = None; _ } -> split 0 spine tree
  | _ -> false
