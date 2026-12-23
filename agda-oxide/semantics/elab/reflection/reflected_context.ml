(* The context that [getContext] gives to a metaprogram. *)

module Queries = Reflection_queries

(* Whether [value] mentions a variable from [slot] on. *)
let escapes core (ctx : Session.ctx) slot value =
  let found = ref false in
  Context.iter_free_levels ctx.level
    (fun level -> if level >= slot then found := true)
    (Eval.quote core ctx.level value);
  !found

let withheld (r : Tc_run.t) (ctx : Session.ctx) =
  Eval.quote r.e.core ctx.level (Tc_run.withheld_value r)

(* Reordered entries need the full environment but only their own
   prefix of the reflected telescope. *)
let reordered_domain (r : Tc_run.t) ctx slot (order : Quotation.context_order)
    ~normalising value =
  let prefix = order.ranks.(slot) in
  let kit = { r.kit with order = Some { order with prefix } } in
  let normal =
    if normalising then
      Quotation.reflect_normal_form r.e ctx kit value
        (lazy (Queries.sort_of r ctx value))
    else None
  in
  match normal with Some term -> term | None -> withheld r ctx

(* The domain of [slot] in the context [inner] of the slots before it, as it
   was written where that is known. *)
let domain (r : Tc_run.t) (ctx : Session.ctx) slot inner type_ ~normalising
    value =
  let sort = lazy (Queries.reflected_sort r inner type_) in
  let written =
    if !(r.normalising) then None
    else
      match Reflection_checks.parameter_domain r ctx slot inner value sort with
      | Some _ as term -> term
      | None -> Reflection_domains.direct r ctx slot inner value sort
  in
  match written with
  | Some term -> term
  | None ->
      Eval.quote r.e.core ctx.level
        (Queries.quote_value r inner ~normalising value sort)

(* Domains that depend on a later slot are withheld when the order of the
   telescope is unavailable. *)
let context (r : Tc_run.t) (ctx : Session.ctx) =
  let e = r.e in
  let pair = Reflection_declarations.sigma_pair r in
  let entry slot (binder : Term.binder) type_ =
    Term.tick e.core;
    let name = if binder.name = "" then "_" else binder.name in
    let type_ = Lazy.force type_ in
    let inner = Context.truncate ctx slot in
    let value = Session.eval e inner type_ in
    let normalising =
      Tc_run.unrestricted r && !(r.normalising) && Queries.can_reflect r value
    in
    let domain =
      match r.kit.order with
      | Some order -> reordered_domain r ctx slot order ~normalising value
      | None when escapes e.core ctx slot value -> withheld r ctx
      | None -> domain r ctx slot inner type_ ~normalising value
    in
    Quotation.construct pair
      [ Term.Lit (Term.text name); Quotation.arg r.kit binder domain ]
  in
  Quotation.list r.kit (Numbered_variables.context_entries r ctx entry)
