(* Whether a type of bounded sizes has a value. *)

let active, is_builtin, solver_expression =
  Sizes_views.(active, is_builtin, solver_expression)

type domain_inhabitation = Inhabited | Possibly_empty | Waiting

let is_waiting e = function
  | Term.VFlex (meta, _) -> not (Term.meta_frozen e.Session.core meta)
  | Term.VBlocked (_, _, blocker) ->
      Term.is_undefined blocker
      || (blocker >= 0 && not (Term.meta_frozen e.core blocker))
  | _ -> false

(* A context entry's upper bound may be blocked even under successors. *)
let rec bound_waits (e : Session.state) value =
  match Eval.force e.core value with
  | Term.VDef (id, [ Term.EApp value ]) when is_builtin e "SIZESUC" id ->
      let value = Eval.force_operand e.core value in
      bound_waits e value
  | value -> is_waiting e value

(* [checkSizeVarNeverZero]: a variable [j : Size< (↑^n i)] enforces
   [i ≥ j + 1 - n]. Every variable starts at zero. Scan from the newest
   variable to [target], so all bounds on a variable have been accumulated
   before using it to refine the minimum of an older one. *)
let positive_variable (e : Session.state) ctx target =
  let minimum = Array.make (ctx.Context.level - target) 0 in
  let rec inspect level waiting types values =
    if minimum.(0) > 0 then Inhabited
    else if level = target then if waiting then Waiting else Possibly_empty
    else (
      Term.tick e.core;
      match (types, values) with
      | ( type_ :: types,
          { Term.operand_raw = Term.VRigid (variable, []) } :: values )
        when variable = level ->
          let forced = Eval.force e.core type_ in
          let waiting =
            match forced with
            | Term.VDef (id, [ Term.EApp upper ]) when is_builtin e "SIZELT" id
              -> (
                let upper = Eval.force_operand e.core upper in
                match solver_expression e upper with
                | Some (Rigid (lower, offset), _)
                  when lower >= target && lower < level ->
                    let index = lower - target in
                    minimum.(index) <-
                      max minimum.(index) (minimum.(level - target) + 1 - offset);
                    waiting
                | _ -> waiting || bound_waits e upper)
            | other -> waiting || is_waiting e other
          in
          inspect (level - 1) waiting types values
      | _ :: types, _ :: values -> inspect (level - 1) waiting types values
      | _ -> raise (Term.Internal "size context length"))
  in
  inspect (ctx.level - 1) false ctx.types (Eval.observed_fields e.core ctx.env)

(* [checkSizeLtSat]: constructing a lambda must not introduce an
   assumption that its bound is strictly positive. This check uses the
   context before the lambda binder is introduced. *)
let domain_inhabitation (e : Session.state) ctx domain =
  match Eval.force e.core domain with
  | Term.VDef (id, [ Term.EApp upper ]) when is_builtin e "SIZELT" id -> (
      let upper = Eval.force_operand e.core upper in
      match Eval.force e.core upper with
      | Term.VDef (id, []) when is_builtin e "SIZEINF" id -> Inhabited
      | Term.VDef (id, [ Term.EApp _ ]) when is_builtin e "SIZESUC" id ->
          Inhabited
      | Term.VRigid (level, []) when level >= 0 && level < ctx.Context.level ->
          positive_variable e ctx level
      | value -> if is_waiting e value then Waiting else Possibly_empty)
  | value -> if is_waiting e value then Waiting else Inhabited

let empty_domain e ctx token domain =
  Session.fail e token
    ("Possibly empty type of sizes: " ^ Session.show e ctx domain)

let require_inhabited_domain e ctx token domain =
  if active e && Option.is_some (Session.builtin e "SIZELT") then
    match domain_inhabitation e ctx domain with
    | Inhabited -> ()
    | Possibly_empty -> empty_domain e ctx token domain
    | Waiting ->
        e.Session.size_domain_checks :=
          {
            Session.domain_ctx = ctx;
            Session.domain_type = domain;
            Session.domain_token = token;
          }
          :: !(e.size_domain_checks)

let retry_domain_checks e ~complete =
  match !(e.Session.size_domain_checks) with
  | [] -> ()
  | waiting ->
      e.size_domain_checks :=
        List.fold_left
          (fun remaining check ->
            let {
              Session.domain_ctx;
              Session.domain_type;
              Session.domain_token;
            } =
              check
            in
            Term.tick e.core;
            match domain_inhabitation e domain_ctx domain_type with
            | Inhabited -> remaining
            | Possibly_empty ->
                empty_domain e domain_ctx domain_token domain_type
            | Waiting when complete ->
                Session.fail e domain_token
                  "cannot decide whether this size domain is inhabited"
            | Waiting -> check :: remaining)
          [] (List.rev waiting)
