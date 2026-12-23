(* Unfolding one clause of a function while some definitions may not be
   unfolded, on terms rather than values. *)

(* Stop at an excluded head, or at a named alias for a path comparison.
   A partial application in the body keeps the caller's trailing arguments. *)
let unfolded ?(alias = false) e level excluded id arguments =
  let core = e.Session.core in
  let rec expose given arguments tree =
    Term.tick core;
    match (tree, arguments) with
    | Term.Bind next, argument :: rest -> expose (argument :: given) rest next
    | Term.Body body, _ -> (
        match Term.spine_view [] body with
        | Term.Def target, _ when alias || List.mem target excluded ->
            let partial =
              Quotation.substitute ~lambda_annotations:true core given body
            in
            let apply fn argument =
              Term.tick core;
              Term.App (fn, argument)
            in
            Some
              (Unify.instantiate_solved core level
                 (List.fold_left apply partial arguments))
        | _ -> None)
    | _ -> None
  in
  if id < 0 || List.mem id excluded || Term.rewrite_rules_for core id <> [] then
    None
  else
    match Term.global core id with
    | {
     definition = Term.Function { tree = Some tree; builtin = None; _ };
     sealed = false;
     _;
    } ->
        expose [] arguments tree
    | _ -> None

let head e level excluded id arguments =
  match Quotation.projected_product e level excluded id arguments with
  | Some _ as product -> product
  | None -> unfolded e level excluded id arguments

let from_nat e = Interface.literal_converter e.Session.view Interface.From_nat

(* Whether all of [ids] are operations of natural numbers. *)
let arithmetic e ids =
  let builtin id =
    match (Term.global e.Session.core id).definition with
    | Term.Function { builtin = Some (Term.Nat_plus | Term.Nat_times); _ } ->
        true
    | _ -> id = from_nat e.session
  in
  ids <> [] && List.for_all builtin ids

(* A homogeneous path and its syntax alias can each be a single
   clause. Compare the entire expanded type before conversion can
   compute an excluded operation in either endpoint. *)
let same_path (r : Tc_run.t) level ids left right =
  let e = r.e in
  let instantiate = Unify.instantiate_solved e.core level in
  let left = instantiate left in
  match Term.spine_view [] left with
  | Term.Def path, [ _; Term.Lam (_, Term.Def carrier); _; _ ]
    when Session.builtin e "PATHP" = Some path
         && Session.builtin e "NATURAL" = Some carrier
         && arithmetic e ids ->
      let rec compare fuel term =
        match Term.spine_view [] term with
        | Term.Def id, _ when id = path -> Term.equal_terms left term
        | Term.Def id, arguments when fuel > 0 -> (
            match unfolded ~alias:true e level ids id arguments with
            | Some body -> compare (fuel - 1) body
            | None -> false)
        | _ -> false
      in
      compare 2 (instantiate right)
  | _ -> false

(* Only a variable or a literal of a natural number can be unquoted without
   unfolding an excluded function. *)
let check_operand (r : Tc_run.t) type_ term =
  let e = r.e in
  let is_natural () =
    match Eval.force e.core type_ with
    | Term.VDef (id, []) -> Session.builtin e "NATURAL" = Some id
    | _ -> false
  in
  let is_atom () =
    match Term.spine_view [] term with
    | (Term.Var _ | Term.Lit (Term.Nat _ | Term.Wide_nat _)), [] -> true
    | Term.Def id, [ _; _; _; Term.Lit (Term.Nat _ | Term.Wide_nat _); _ ] ->
        id = from_nat e.session
    | _ -> false
  in
  if Tc_run.restricts_functions r && not (is_natural () && is_atom ()) then
    Session.unsupported e r.token
      "restricted unquoteTC outside natural operands"

(* Agda exposes the still-open parameter of a local signature
   applied to its original explicit variables. Under one binder each
   outer index is shifted by one. Preserve the application for inspection
   only. The tactic does not acquire a new hole it can solve. *)
let open_product (r : Tc_run.t) (ctx : Session.ctx) ids written body sort =
  let core = r.e.core in
  let rec outer_variables count = function
    | [] -> count = 0
    | Term.Var index :: rest when index = count && count > 0 ->
        Term.tick core;
        outer_variables (count - 1) rest
    | _ -> false
  in
  let parameter meta arguments =
    (not (Term.meta_solved core meta || Session.Generated.mem meta !(r.holes)))
    && outer_variables ctx.level arguments
  in
  let explicit (binder : Term.binder) = binder.visibility = Term.Explicit in
  match Term.spine_view [] body with
  | Term.Def id, _ when List.mem id ids && List.for_all explicit ctx.binders ->
      Option.map
        (fun term -> (id, term))
        (Quotation.reflect_tc_term ~parameter r.e ctx r.kit written sort)
  | _ -> None
