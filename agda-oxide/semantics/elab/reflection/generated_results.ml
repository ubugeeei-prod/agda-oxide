(* The written type at a goal inside generated clauses, where the split
   context no longer shows it. *)

(* A pattern lambda can capture the enclosing context and split
   one more argument without introducing any fields. Its result
   remains below exactly the original telescope. *)
let single_pattern (p : Session.problem) =
  p.flexible > 0
  && p.flexible + 1 = p.ctx.level
  &&
  match p.exposed with [ slot ] -> slot.exposed_slot = p.flexible | _ -> false

(* Whether the exposed slots are exactly the first [count] slots. *)
let covers_telescope count (exposed : Session.exposed list) =
  let seen = Array.make count false in
  List.for_all
    (fun { Session.exposed_slot = slot; _ } ->
      let fresh = slot >= 0 && slot < count && not seen.(slot) in
      if fresh then seen.(slot) <- true;
      fresh)
    exposed

(* The type under the first [count] binders of [type_]. *)
let rec codomain core count type_ =
  Term.tick core;
  match type_ with
  | _ when count = 0 -> Some type_
  | Term.Pi (_, _, body) -> codomain core (count - 1) body
  | _ -> None

(* Splitting a parameter can add fields and pattern aliases to the
   context. Use the original generated result only when the exposed
   slots describe a complete permutation of the telescope. *)
let generated_result e (p : Session.problem) =
  let core = e.Session.core in
  if
    p.owner < 0 || p.flexible <> 0 || p.boundaries <> []
    || not (Session.Ids.mem e.with_parents p.owner)
  then None
  else
    let count = List.length p.exposed in
    Term.charge core count;
    if count <= p.ctx.level && covers_telescope count p.exposed then
      codomain core count (Term.global core p.owner).type_
    else None

(* The parameter of [info]'s datatype that its first field, past the
   parameters, has as its explicit domain. *)
let parameter_domain core (info : Term.constructor) signature =
  match codomain core info.parameters signature with
  | Some (Term.Pi (binder, Term.Var index, _))
    when index >= 0 && index < info.parameters
         && binder.visibility = Term.Explicit ->
      Some (info.parameters - 1 - index)
  | _ -> None

(* A field whose domain is a parameter of the enclosing datatype
   inherits the syntax of that argument. Check that the actual domain
   is the same value supplied by the clause target. *)
let generated_parameter ?written e (p : Session.problem)
    (info : Term.constructor) target signature =
  let core = e.Session.core in
  let supplied position =
    match Eval.force core p.target with
    | Term.VDef (datatype, spine) when datatype = info.datatype -> (
        match List.nth_opt (Session.arguments_of_spine e spine) position with
        | Some value -> value == target
        | None -> false)
    | _ -> false
  in
  let argument position written =
    match Term.spine_view [] written with
    | Term.Def id, arguments when id = info.datatype ->
        List.nth_opt arguments position
    | _ -> None
  in
  match parameter_domain core info signature with
  | Some position when supplied position ->
      let result =
        if Option.is_some written then written else generated_result e p
      in
      Option.bind result (argument position)
  | _ -> None
