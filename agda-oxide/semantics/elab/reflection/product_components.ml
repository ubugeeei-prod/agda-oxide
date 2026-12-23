(* A product that a tactic inspects before unification has determined it: the
   two components are shown separately, each in its own scope. *)

let pending_type (e : Session.state) (ctx : Session.ctx) id value =
  let core = e.core in
  let matching (goal : Session.obligation) =
    Term.tick core;
    match goal.obligation_meta with
    | Term.VFlex (meta, _)
      when meta = id
           && goal.obligation_ctx.env == ctx.env
           && Term.equal_terms
                (Session.quote e ctx value)
                (Session.quote e ctx goal.obligation_meta) ->
        Some (Eval.force core goal.obligation_type)
    | _ -> None
  in
  List.find_map matching e.obligations

(* A freshly supplied family can still be waiting for unification.
   Split just its last application from the captured context. *)
let applied_sort (r : Tc_run.t) (ctx : Session.ctx) id index prefix =
  let core = r.e.core in
  match pending_type r.e ctx id (Term.VFlex (id, prefix)) with
  | Some (Term.VPi (binder, _, body))
    when binder.visibility = Term.Explicit
         && not (binder.irrelevant || binder.erased) -> (
      let result = Eval.instantiate core body (Eval.force_operand core index) in
      match Eval.force core result with
      | Term.VSort (Term.VUniverse _) as sort -> Some sort
      | _ -> None)
  | _ -> None

(* The pending obligation can describe the carrier itself rather than
   a family applied to one more argument. Keep the exact context spine. *)
let pending_sort (r : Tc_run.t) (ctx : Session.ctx) id spine =
  if not (Tc_run.at_origin r ctx) then None
  else
    match pending_type r.e ctx id (Term.VFlex (id, spine)) with
    | Some (Term.VSort (Term.VUniverse _) as sort) -> Some sort
    | _ -> (
        match spine with
        | Term.EApp index :: prefix -> applied_sort r ctx id index prefix
        | _ -> None)

(* The sort of a function from [domain] to a universe, if the domain is a
   carrier whose own sort is recorded by a pending obligation. *)
let family_sort (r : Tc_run.t) (ctx : Session.ctx) domain body =
  let e = r.e in
  let core = e.core in
  let result = Eval.instantiate core body (Term.VRigid (ctx.level, [])) in
  match (Eval.force core domain, Eval.force core result) with
  | (Term.VFlex (id, _) as carrier), Term.VSort (Term.VUniverse level)
    when not (Term.free_in 0 (Eval.quote core (ctx.level + 1) level)) -> (
      match pending_type e ctx id carrier with
      | Some (Term.VSort (Term.VUniverse _ as sort)) ->
          let successor = Term.VUniverse (Eval.level_successor core level) in
          Some (Term.VSort (Unify.pi_sort core ctx.level sort successor))
      | _ -> None)
  | _ -> None

(* A checked family can range over a carrier whose type is recorded
   by a pending obligation. Use its sort only for that exact application
   in its original context. Leave the obligation for the solver. *)
let component_sort (r : Tc_run.t) (ctx : Session.ctx) value =
  let recorded =
    match Eval.force r.e.core value with
    | Term.VFlex (id, spine) -> pending_sort r ctx id spine
    | Term.VPi (_, domain, body) when Tc_run.at_origin r ctx ->
        family_sort r ctx domain body
    | _ -> None
  in
  match recorded with
  | Some sort -> sort
  | None -> Reflection_queries.sort_of r ctx value

let is_ordinary (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.irrelevant || binder.erased)

(* Whether the domain [input], written [domain], can be shown on its own: it
   is solved, or its sort can still be found. *)
let is_available (r : Tc_run.t) (ctx : Session.ctx) input domain =
  let core = r.e.core in
  (not (Instances.exists_meta (fun _ -> true) domain))
  ||
  match Eval.force core input with
  | Term.VFlex (id, spine) -> Option.is_some (pending_sort r ctx id spine)
  | Term.VPi (binder, _, _) -> is_ordinary binder
  | Term.VRigid (slot, [ Term.EApp index ])
    when slot >= 0 && slot < ctx.level
         && Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
    -> (
      match Eval.force_operand core index with
      | Term.VFlex _ -> true
      | _ -> false)
  | _ -> false

(* Whether the withheld product was made in the context where it is read. *)
let in_scope (r : Tc_run.t) ctx = function
  | Tc_run.Original_context -> Tc_run.at_origin r ctx
  | Tc_run.Product_component _ as origin ->
      Hole_scopes.check r ctx origin;
      true
  | _ -> false

(* The product from [input] to [result], both of them withheld. *)
let shown (r : Tc_run.t) (ctx : Session.ctx) (binder : Term.binder) input body =
  let e = r.e and kit = r.kit in
  let scope = Session.bind e ctx binder.name binder input in
  let result = Eval.instantiate e.core body (Term.VRigid (ctx.level, [])) in
  let opaque scope value =
    let sort = lazy (component_sort r scope value) in
    Session.quote e scope
      (Tc_run.withhold_as (Tc_run.Product_component scope) r scope value sort)
  in
  let domain = Quotation.arg kit binder (opaque ctx input) in
  let codomain = Quotation.abstraction kit binder (opaque scope result) in
  Session.eval e ctx (Quotation.construct kit.pi [ domain; codomain ])

(* A helper can lose the syntax of a product even with a known domain.
   A telescope can bind a family over a pending carrier and then use
   that family at a pending index. Keep each component in its scope. *)
let open_product (r : Tc_run.t) (ctx : Session.ctx) source value =
  let core = r.e.core in
  match source with
  | Term.VDef (id, [ Term.EApp key ])
    when id = Term.erased && Tc_run.unrestricted r && Tc_run.plain_numbering r
         && not (r.speculating || Eval.rewriting_active core) -> (
      match (Eval.force_operand core key, Eval.force core value) with
      | Term.VLit (Term.Metavariable key), Term.VPi (binder, input, body)
        when is_ordinary binder -> (
          match Hashtbl.find_opt r.stand_ins key with
          | Some (Term.Pi (written, domain, _), _, level, origin)
            when level = ctx.level && in_scope r ctx origin
                 && written.name = binder.name && is_ordinary written
                 && is_available r ctx input domain ->
              Some (shown r ctx binder input body)
          | _ -> None)
      | _ -> None)
  | _ -> None
