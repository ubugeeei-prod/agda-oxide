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

(* The older slot supplies the same head of a nested pair. Reject
   different paths even when both endpoints have the same type. *)
let paired_tails e ~flexible x left y right =
  let rec same xs ys =
    match (xs, ys) with
    | [], [] -> true
    | Term.EProj (1, p) :: xs, Term.EProj (1, q) :: ys when p = q ->
        Term.tick e.Session.core;
        same xs ys
    | _ -> false
  in
  x <> y
  && min x y >= 0
  && max x y >= flexible
  &&
  match (left, right) with
  | Term.EProj (0, p) :: (_ :: _ :: _ as xs), Term.EProj (0, q) :: ys ->
      p = q && same xs ys
  | _ -> false

let relevant_field (e : Session.state) p =
  not
    (Session.Ids.mem e.session.erased p
    || Session.Ids.mem e.session.irrelevant p)

let projected_type e ctx field slot spine =
  let rec follow t head = function
    | [] -> Some t
    | (Term.EProj (i, p) as step) :: rest -> (
        Term.tick e.Session.core;
        if Option.is_none (field (Eval.force e.core t) i p) then None
        else
          match Session.spine_type e t head [ step ] with
          | None -> None
          | Some t -> follow t (Eval.project e.core head i p) rest)
    | _ -> None
  in
  let b = Context.slot_binder ctx slot in
  if b.erased || b.irrelevant then None
  else
    follow
      (Context.slot_type ctx slot)
      (Context.slot_value e.core ctx slot)
      (List.rev spine)
