(* Agda's eta-contraction of lambdas on the way to a reflected term. *)

(* Whether de Bruijn index [index] occurs in [term]. *)
let rec occurs index = function
  | Term.Var found -> found = index
  | Term.Lam (_, body) -> occurs (index + 1) body
  | Term.Pi (binder, domain, codomain) ->
      Term.binder_uses (occurs index) binder
      || occurs index domain
      || occurs (index + 1) codomain
  | Term.App (head, argument) -> occurs index head || occurs index argument
  | Term.Proj (record, _, _) -> occurs index record
  | Term.Sort (Term.Universe term | Term.Proposition term | Term.Strict term) ->
      occurs index term
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> false

(* Remove unused variables at the front of a term's context. *)
let rec lower count depth = function
  | Term.Var index when index >= depth + count -> Term.var (index - count)
  | Term.Lam (binder, body) -> Term.Lam (binder, lower count (depth + 1) body)
  | Term.Pi (binder, domain, codomain) ->
      Term.Pi
        ( Term.map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) codomain )
  | Term.App (head, argument) ->
      Term.App (lower count depth head, lower count depth argument)
  | Term.Proj (record, field, projection) ->
      Term.Proj (lower count depth record, field, projection)
  | Term.Sort sort ->
      Term.Sort (Written_terms.map_level (lower count depth) sort)
  | term -> term

(* Whether [term] applies a projection to its record, which Agda writes as
   a projection of the record and never contracts. *)
let projection e term =
  match Term.spine_view [] term with
  | Term.Def id, arguments -> (
      match Session.Ids.find_opt e.Session.session.fields id with
      | Some (record, _) ->
          List.length arguments
          = (Term.datatype_info e.core record).Term.parameters + 1
      | None -> false)
  | _ -> false

(* Agda's [etaContract] on lambdas, from the inside out: [λ x → f x] is [f]
   when [f] does not use [x]. *)
let eta_contract ?(paths = false) e term =
  (* [Session.path_application] supplies the level, family and both
     endpoints before the path and the interval variable. *)
  let is_path_apply prefix =
    match Term.spine4 prefix with
    | Term.Applied4 (Term.Def id, _, _, _, _) ->
        Some id = Session.builtin e "PATHAPPLY"
    | _ -> false
  in
  let rec contract = function
    | Term.Lam (binder, body) -> (
        match contract body with
        | Term.App (Term.App (prefix, path), Term.Var 0)
          when paths && is_path_apply prefix && not (occurs 0 path) ->
            lower 1 0 path
        | Term.App (head, Term.Var 0) as body
          when (not (occurs 0 head)) && not (projection e body) ->
            lower 1 0 head
        | body -> Term.Lam (binder, body))
    | Term.Pi (binder, domain, codomain) ->
        Term.Pi (binder, contract domain, contract codomain)
    | Term.App (head, argument) -> Term.App (contract head, contract argument)
    | Term.Proj (record, field, projection) ->
        Term.Proj (contract record, field, projection)
    | Term.Sort sort -> Term.Sort (Written_terms.map_level contract sort)
    | term -> term
  in
  contract term
