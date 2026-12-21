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

let tail_shape spine value =
  (* Two-step constructor matches use solve_nested below. *)
  match (value, spine) with
  | Term.VRigid _, [ Term.EProj (0, _); Term.EProj (1, _) ]
  | _, Term.EProj (0, _) :: Term.EProj (1, _) :: Term.EProj (1, _) :: _ ->
      true
  | _ -> false

(* Accept a neutral call only under exactly the same projection path.
   Strip no application and do not look through a blocked metavariable. *)
let projected_call e target = function
  | Term.VBlocked (id, spine, blocker)
    when id >= 0 && relevant_field e id
         && (blocker = Term.rigid
            || blocker = Term.undefined id
               && (Term.global e.core id).Term.sealed) ->
      let rec path suffix steps rest =
        Term.tick e.Session.core;
        match (steps, rest) with
        | Term.EProj (i, p) :: steps, (Term.EProj (j, q) as step) :: rest
          when i = j && p = q ->
            path (step :: suffix) steps rest
        | [], (Term.EApp _ :: _ as args)
          when List.for_all
                 (fun arg ->
                   Term.tick e.core;
                   match arg with Term.EApp _ -> true | _ -> false)
                 args ->
            Some (Term.VBlocked (id, args, blocker), suffix)
        | _ -> None
      in
      path [] target spine
  | _ -> None

let projected_type e ctx field target replacement =
  let rec follow t head = function
    | [] -> Some t
    | (Term.EProj (i, p) as step) :: rest -> (
        Term.tick e.Session.core;
        if
          (not (relevant_field e p))
          || Option.is_none (field (Eval.force e.core t) i p)
        then None
        else
          match Session.spine_type e t head [ step ] with
          | None -> None
          | Some t -> follow t (Eval.project e.core head i p) rest)
    | _ -> None
  in
  match replacement with
  | Term.VRigid (slot, spine) ->
      let b = Context.slot_binder ctx slot in
      if b.erased || b.irrelevant then None
      else
        follow
          (Context.slot_type ctx slot)
          (Context.slot_value e.core ctx slot)
          (List.rev spine)
  | _ ->
      Option.bind (projected_call e target replacement) (fun (head, suffix) ->
          Option.bind (Session.type_of e ctx head) (fun t ->
              follow t head suffix))
