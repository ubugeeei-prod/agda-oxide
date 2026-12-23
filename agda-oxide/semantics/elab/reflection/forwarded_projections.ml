(* A projection-like definition can forward a field while permuting its
   arguments. The raw application includes inferred record parameters that
   the general independence check cannot discard. Require a direct forwarding
   of the parameter prefix and a bare record variable. *)

(* Whether [parameters] are the last [width] variables in order. *)
let rec are_binders core width = function
  | [] -> width = 0
  | Term.Var index :: rest when index = width - 1 ->
      Term.tick core;
      are_binders core index rest
  | _ -> false

(* Whether the argument after [width] parameters is a record applied to
   exactly those parameters. *)
let rec takes_record e width position signature =
  let core = e.Session.core in
  Term.tick core;
  match signature with
  | Term.Pi (_, domain, _) when position = width -> (
      match Term.spine_view [] domain with
      | Term.Def record, parameters when record >= 0 -> (
          match Session.datatype_of e record with
          | Some { Term.record = true; _ } -> are_binders core width parameters
          | _ -> false)
      | _ -> false)
  | Term.Pi (_, _, body) -> takes_record e width (position + 1) body
  | _ -> false

(* Whether a body below [depth] binders applies a field to the first [width]
   of them, then the record variable that follows, then other variables. *)
let forwards_prefix ~depth ~width arguments =
  let later = function
    | Term.Var index -> index >= 0 && index < depth - 1 - width
    | _ -> false
  in
  let rec prefix position = function
    | Term.Var index :: rest when index = depth - 1 - position ->
        if position < width then prefix (position + 1) rest
        else List.for_all later rest
    | _ -> false
  in
  prefix 0 arguments

let forwarded_projection e id arguments =
  let core = e.Session.core in
  let field depth body =
    match Term.spine_view [] (Unify.instantiate_solved core depth body) with
    | Term.Def field, arguments when field >= 0 -> (
        match Session.projection_site e field with
        | Some (origin, width)
          when width > 0 && width < depth
               && takes_record e width 0 (Term.global core id).type_
               && forwards_prefix ~depth ~width arguments ->
            Some origin
        | _ -> None)
    | _ -> None
  in
  let rec forwarded depth arguments tree =
    Term.tick core;
    match (arguments, tree) with
    | _ :: rest, Term.Bind body -> forwarded (depth + 1) rest body
    | [], Term.Body body -> field depth body
    | _ -> None
  in
  match Term.global core id with
  | {
   Term.definition = Term.Function { tree = Some tree; _ };
   projection_status = Term.Projection_candidate;
   sealed = false;
   _;
  }
    when not (Session.Ids.mem e.session.not_projection_like id) ->
      forwarded 0 arguments tree
  | _ -> None
