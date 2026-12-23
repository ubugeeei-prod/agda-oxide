(* Operations on the written form of a core term. Each keeps what it does
   not have to change, since a metaprogram can observe it. *)

let apply fn arguments =
  List.fold_left (fun fn argument -> Term.App (fn, argument)) fn arguments

let map_level f = function
  | Term.Universe level -> Term.Universe (f level)
  | Term.Proposition level -> Term.Proposition (f level)
  | Term.Strict level -> Term.Strict (f level)
  | sort -> sort

let rec mentions_number = function
  | Term.Lit (Term.Nat _ | Term.Wide_nat _) -> true
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> mentions_number body
  | Term.Pi (_, domain, body) | Term.App (domain, body) ->
      mentions_number domain || mentions_number body
  | Term.Proj (record, _, _) -> mentions_number record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      mentions_number level
  | Term.Sort _ -> false

(* Readback moves values from the environment into lambda bodies. Check
   the syntax itself before evaluating it in a fresh environment. *)
let rec contains_stand_in core term =
  Term.tick core;
  let visit = contains_stand_in core in
  match term with
  | Term.Def id -> id = Term.erased
  | Term.Lam (binder, body) -> Term.binder_uses visit binder || visit body
  | Term.Pi (binder, domain, body) ->
      Term.binder_uses visit binder || visit domain || visit body
  | Term.App (fn, arg) -> visit fn || visit arg
  | Term.Proj (record, _, _) -> visit record
  | Term.Sort (Term.Universe t | Term.Proposition t | Term.Strict t) -> visit t
  | Term.Sort _ | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false

(* Visit free variables underneath their local binders. Both substitution
   of a lifted let and replay of a TC operand must preserve its syntax. *)
let map_variables ?(lambda_annotations = false) ?(expand = fun _ _ -> None)
    ?module_prefix core replace term =
  (* A local definition captures even the slots defined by constructor
     patterns. The reflector omits the exact module prefix. Only remap the
     remaining arguments. *)
  let supplied bound head arguments =
    match (module_prefix, head) with
    | Some (e, kit, level), Term.Def id when id >= 0 ->
        Quotation_kit.supplied_parameters e kit (level + bound) id arguments
    | _ -> 0
  in
  let rec go bound term =
    Term.tick core;
    let depth = Term.depth core in
    Term.enter core;
    let same = go bound in
    let under = go (bound + 1) in
    let term =
      match term with
      | Term.Var index when index >= bound -> replace bound (index - bound)
      | Term.Lam (binder, body) ->
          (* A carrier copied from a signature retains its open levels.
            Reflected lambda syntax does not expose this metadata. *)
          let binder =
            if lambda_annotations then Term.map_binder_terms same binder
            else binder
          in
          Term.Lam (binder, under body)
      | Term.Pi (binder, domain, body) ->
          Term.Pi (Term.map_binder_terms same binder, same domain, under body)
      | Term.App _ | Term.Def _ -> (
          let head, arguments = Term.spine_view [] term in
          match expand head arguments with
          | Some expanded -> same expanded
          | None ->
              let head =
                match head with Term.Def _ -> head | _ -> same head
              in
              let supplied = supplied bound head arguments in
              let visit index argument =
                if index < supplied then (
                  Term.tick core;
                  argument)
                else same argument
              in
              apply head (List.mapi visit arguments))
      | Term.Proj (record, field, projection) ->
          Term.Proj (same record, field, projection)
      | Term.Sort sort -> Term.Sort (map_level same sort)
      | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> term
    in
    Term.restore_depth core depth;
    term
  in
  go 0 term

(* A module reference supplies a prefix of the current context. Strip
   exactly those binders, preserving the written syntax of the result.
   Only plain variables can be transported by weakening alone. *)
let signature_in_context core (ctx : Context.t) free signature =
  let rec expose slot term =
    if slot = free then
      let extra = ctx.level - free in
      if free = 0 || extra = 0 then Some term
      else
        Some
          (map_variables ~lambda_annotations:true core
             (fun bound index -> Term.var (bound + index + extra))
             term)
    else
      match term with
      | Term.Pi (_, _, body)
        when Quotation_variables.variable_slot core ctx.level ctx.env
               (ctx.level - 1 - slot) ->
          Term.tick core;
          expose (slot + 1) body
      | _ -> None
  in
  expose 0 signature

(* The body binds slot zero. Only outer slots that occur in it can carry
   withheld syntax into the quotation, even if evaluation saved more. *)
let captures core test (closure : Term.closure) =
  match closure.env with
  | [] -> false
  | env ->
      let used = Array.make (List.length env) false in
      let mark bound index =
        if index > 0 && index <= Array.length used then used.(index - 1) <- true;
        Term.var (bound + index)
      in
      ignore (map_variables ~lambda_annotations:true core mark closure.body);
      let rec loop slot = function
        | [] -> false
        | cell :: rest ->
            Term.tick core;
            (used.(slot) && test (Eval.force_operand core cell))
            || loop (slot + 1) rest
      in
      loop 0 env

(* The newest argument is variable zero. Arguments from the caller move
   under the binders of the body. The outer variables of a beta redex
   lose the slots of the binders that have just been consumed. *)
let substitute ?(lambda_annotations = false) core arguments body =
  match arguments with
  | [] -> body
  | _ ->
      let arguments = Array.of_list arguments in
      let count = Array.length arguments in
      map_variables ~lambda_annotations core
        (fun bound index ->
          if index >= count then Term.var (bound + index - count)
          else if bound = 0 then arguments.(index)
          else
            map_variables ~lambda_annotations core
              (fun local index -> Term.var (local + index + bound))
              arguments.(index))
        body
