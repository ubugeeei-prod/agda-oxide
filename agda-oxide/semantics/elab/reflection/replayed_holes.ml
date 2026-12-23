(* Using the solution of a hole made under [extendContext] in the body of a
   generated clause. *)

let largest_width = 8

let rigid core value =
  match Eval.force core value with
  | Term.VRigid (slot, []) -> Some slot
  | _ -> None

(* The variable that the position [index] of [ctx] stands for. *)
let variable core (ctx : Session.ctx) index =
  rigid core (Eval.force_operand core (List.nth ctx.env index))

let is_explicit (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.irrelevant || binder.erased)

(* Whether the outer part of [scope] is the original context, and that of
   [ctx] a copy of it whose variables stand for themselves. *)
let share_origin (r : Tc_run.t) scope ctx =
  let core = r.e.core and root = r.origin in
  let outer = Context.truncate scope root.level in
  let copy = Context.truncate ctx root.level in
  let same left right =
    Term.tick core;
    left == right
  in
  let rec in_order level = function
    | [] -> level = 0
    | cell :: rest ->
        Term.tick core;
        rigid core (Eval.force_operand core cell) = Some (level - 1)
        && in_order (level - 1) rest
  in
  outer.env == root.env && outer.types == root.types
  && outer.binders == root.binders
  && outer.bound == root.bound
  && List.for_all2 same root.types copy.types
  && List.for_all2 same root.bound copy.bound
  && List.for_all2
       (fun left right -> is_explicit left && is_explicit right)
       root.binders copy.binders
  && in_order root.level copy.env

(* The compiler inserts a scrutinee and its fields before introducing the
   telescope aliases. So the last [width] positions of [ctx] are aliases, and
   the [width] before them are the fields. Both have to match the variables of
   [scope], at a type that is a variable of the original context. *)
let fields_align (r : Tc_run.t) (clause : Tc_run.clause_scope)
    (scope : Session.ctx) (ctx : Session.ctx) width =
  let core = r.e.core and root = r.origin in
  let type_at (ctx : Session.ctx) index =
    rigid core (List.nth ctx.types index)
  in
  let aligned index =
    let alias = index and field = width + index in
    let level = root.level + width - index in
    let type_ = type_at scope index in
    clause.slots.(index) = Some (ctx.level - index - 1)
    && (match type_ with
       | Some slot -> slot >= 0 && slot < root.level
       | None -> false)
    && type_at ctx alias = type_
    && type_at ctx field = type_
    && variable core ctx alias = Some level
    && variable core ctx field = Some level
    && variable core scope index = Some (scope.level - index - 1)
    && List.nth scope.bound index
    && (not (List.nth ctx.bound alias))
    && List.nth ctx.bound field
    && is_explicit (List.nth scope.binders index)
    && is_explicit (List.nth ctx.binders alias)
    && is_explicit (List.nth ctx.binders field)
  in
  let rec from index = index = width || (aligned index && from (index + 1)) in
  from 0

(* The field, of [width], that a solution over [scope] projects. *)
let projected_field core (scope : Session.ctx) width solution =
  let rec body binders = function
    | Term.Lam (_, inner) when binders > 0 ->
        Term.tick core;
        body (binders - 1) inner
    | Term.Var index when binders = 0 && index >= 0 && index < width ->
        Some index
    | _ -> None
  in
  match solution with
  | Some (Term.VLam (_, { env = []; body = term })) ->
      body (scope.level - 1) term
  | _ -> None

(* The clause whose body is being checked, if it has the shape that the
   compiler gives to a clause over [width] fields and nothing else about the
   run changes what the hole means. *)
let generated_clause (r : Tc_run.t) (ctx : Session.ctx) width =
  match r.clause with
  | Some clause
    when width > 0 && width <= largest_width
         && Array.length clause.slots = width
         && clause.base = ctx.level
         && ctx.level = r.origin.level + 1 + (2 * width)
         && Tc_run.at_origin r clause.outer
         && !(r.catching) = 0 && (not r.speculating) && r.inserted = []
         && r.kit.order = None
         && (not (Eval.rewriting_active r.e.core))
         && Tc_run.unrestricted r ->
      Some clause
  | _ -> None

(* A solved hole made under extendContext can supply a generated branch's
   body. Only replay an exact projection of one field. The original spine
   has no clause slots. *)
let replay (r : Tc_run.t) (ctx : Session.ctx) value id
    ((domain, target, scope, source) : Tc_run.hole) : Tc_run.hole option =
  let e = r.e in
  let core = e.core in
  let width = scope.level - r.origin.level in
  let is_own_syntax () =
    Term.equal_terms
      (Session.quote e ctx value)
      (Reflection_holes.syntax { r with clause = None } scope id domain)
  in
  let is_own_hole =
    id >= 0
    && id < Term.meta_count core
    && not (Session.Generated.mem id !(r.local_domains))
  in
  match (generated_clause r ctx width, source) with
  | Some clause, Some _ when is_own_hole -> (
      match projected_field core scope width core.metas.(id).solution with
      | Some field
        when fields_align r clause scope ctx width
             && share_origin r scope ctx && is_own_syntax ()
             && rigid core (Session.eval e scope domain)
                = Some (scope.level - 1 - field)
             && Unify.convertible core ctx.level (List.nth ctx.types field)
                  target ->
          Heads.relevant_use e ctx r.token field;
          Some (Term.Var field, List.nth ctx.types field, ctx, None)
      | _ -> None)
  | _ -> None
