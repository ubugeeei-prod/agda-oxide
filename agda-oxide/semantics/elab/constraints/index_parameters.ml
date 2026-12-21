(* A constructor can carry a parameter inferred later by the body. A hole
   applied only to variables preceding the pair cannot later capture its
   first projection. Check the whole constructor tree, without descending
   into binders or attempting to solve the holes here. *)
let independent (e : Session.state) level slot term =
  let earlier = function
    | Term.Var i -> i >= level - slot && i < level
    | _ -> false
  in
  let rec check depth root prefix term =
    if depth = 0 then false
    else (
      Term.tick e.core;
      match term with
      | Term.Con _ -> true
      | Term.Meta _ -> (not root) && prefix
      | Term.Var _ -> (not root) && prefix
      | Term.App (fn, x) ->
          check (depth - 1) false true x
          && check (depth - 1) root (prefix && earlier x) fn
      | _ -> false)
  in
  check 128 true true term

let blocked e level slot field term =
  Session.term_has_meta e term
  && (field <> 0 || not (independent e level slot term))
