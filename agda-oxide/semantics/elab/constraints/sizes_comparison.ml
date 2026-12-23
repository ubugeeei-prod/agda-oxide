include Sizes_views

(* [isBounded]: the bound [u] of a variable of type [Size< u]. *)
let bound e ctx level =
  if level >= ctx.Context.level then None
  else
    match size_type e (Context.slot_type ctx level) with
    | Some bound -> bound
    | None -> None

(* [oldSizeExpr], for [trivial]: a variable or a metavariable applied to
   variables, plus an offset. *)
let rec old_size_expression (e : Session.state) value =
  match Eval.force e.core value with
  | Term.VDef (id, [ Term.EApp inner ]) when is_builtin e "SIZESUC" id ->
      let inner = Eval.force_operand e.core inner in
      Option.map (fun (head, n) -> (head, n + 1)) (old_size_expression e inner)
  | Term.VRigid (level, []) -> Some (`Rigid level, 0)
  | Term.VFlex (meta, spine) ->
      let variables =
        List.map
          (function
            | Term.EApp value -> (
                let value = Eval.force_operand e.core value in
                match Eval.force e.core value with
                | Term.VRigid (level, []) -> Some level
                | _ -> None)
            | Term.EProj _ -> None)
          spine
      in
      if List.for_all Option.is_some variables then
        let variables = List.map Option.get variables in
        if
          List.length (List.sort_uniq compare variables) = List.length variables
        then Some (`Meta (meta, variables), 0)
        else None
      else None
  | _ -> None

let trivial e left right =
  match (old_size_expression e left, old_size_expression e right) with
  | Some (a, n), Some (b, m) -> a = b && n <= m
  | _ -> false

type comparison = Leq | Eq

(* Compare two sizes ([compareSizes]). With [assign], a comparison that
   needs metavariables is postponed and an equation may solve them; without
   it, as when alternatives are tried, either fails with [Mismatch]. *)
let rec compare_sizes e ctx token ~assign cmp left right =
  compare_max_views e ctx token ~assign cmp (max_view e left) (max_view e right)

and compare_max_views e ctx token ~assign cmp us vs =
  match (cmp, us, vs) with
  | Leq, _, Infinite :: _ -> ()
  | cmp, [ u ], [ v ] -> compare_views e ctx token ~assign cmp u v
  | Leq, us, [ v ] ->
      List.iter (fun u -> compare_views e ctx token ~assign Leq u v) us
  | Leq, us, vs -> List.iter (fun u -> below_max e ctx token ~assign u vs) us
  | Eq, us, vs ->
      compare_max_views e ctx token ~assign Leq us vs;
      compare_max_views e ctx token ~assign Leq vs us

(* [compareBelowMax]: some alternative must hold without solving anything;
   otherwise the comparison waits as a whole. *)
and below_max e ctx token ~assign u vs =
  let holds v =
    match compare_views e ctx token ~assign:false Leq u v with
    | () -> true
    | exception Term.Mismatch -> false
  in
  if not (List.exists holds vs) then
    give_up e ctx token ~assign (unview e u) (unview_max e vs)

and compare_views e ctx token ~assign cmp left right =
  let left, right = remove_successors left right in
  let continue () =
    let u = unview e left and v = unview e right in
    if assign then Unify.equate e.Session.core ctx.Context.level u v
    else if not (Unify.convertible e.core ctx.level u v) then
      raise Term.Mismatch
  in
  match (cmp, left, right) with
  | Leq, _, Infinite -> ()
  | Eq, Infinite, Infinite -> ()
  | Eq, Variable _, Infinite -> raise Term.Mismatch
  | _, Infinite, Variable _ -> raise Term.Mismatch
  | _, Infinite, _ -> continue ()
  (* Projections are outside the size graph. Reflexivity still holds
     when their values agree without assigning metavariables. *)
  | Leq, Other u, Other v when Unify.convertible e.core ctx.level u v -> ()
  | Leq, Variable (i, n), Variable (j, m) when i = j ->
      if n > m then raise Term.Mismatch
  | Leq, Variable (i, n), Variable (_, _) -> (
      match bound e ctx i with
      | None -> raise Term.Mismatch
      | Some above ->
          (* [i < above], so in the worst case [i + 1 = above]. *)
          let v = unview e right in
          if n > 0 then
            compare_sizes e ctx token ~assign Leq (successors e (n - 1) above) v
          else compare_sizes e ctx token ~assign Leq above (successor e v))
  | Leq, _, _ ->
      let u = unview e left and v = unview e right in
      if not (trivial e u v) then give_up e ctx token ~assign u v
  | Eq, _, _ -> continue ()

(* [giveUp]. *)
and give_up e ctx token ~assign left right =
  if not assign then raise Term.Mismatch;
  e.Session.size_constraints :=
    {
      Session.size_ctx = ctx;
      Session.size_left = left;
      Session.size_right = right;
      Session.size_token = token;
    }
    :: !(e.size_constraints)

(* A sealed local signature cannot wait for its body. Keep comparisons
   from the enclosing declaration pending until it has all its bounds.
   If a nested solver rebuilt the list, the boundary is no longer known. *)
let with_signature_constraints (e : Session.state) pending solve =
  let constraints = e.size_constraints in
  let rec take acc rest =
    if rest == pending then (
      constraints := List.rev acc;
      Fun.protect solve ~finally:(fun () ->
          constraints := List.rev_append (List.rev !constraints) pending))
    else
      match rest with
      | [] -> ()
      | c :: rest ->
          Term.tick e.core;
          take (c :: acc) rest
  in
  if pending = [] then solve () else take [] !constraints
