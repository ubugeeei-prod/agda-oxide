(* A record that contains projections of the slot it would solve. *)

type occurrence = {
  e : Session.state;
  ctx : Session.ctx;
  slot : int;
  data : int;  (** The record type. *)
}

let is_live ctx slot =
  slot >= 0 && slot < ctx.Context.level
  && Index_dependencies.relevant_slot ctx slot

(* Module members can share the same parameters. Both receivers
   must use the same earlier rigid slot at every position. *)
let rec same_parameters core ctx ~before left right =
  match (left, right) with
  | [], [] -> true
  | Term.EApp x :: xs, Term.EApp y :: ys -> (
      Term.tick core;
      match (Eval.force_operand core x, Eval.force_operand core y) with
      | Term.VRigid (i, []), Term.VRigid (j, [])
        when i = j && i < before && is_live ctx i ->
          same_parameters core ctx ~before xs ys
      | _ -> false)
  | _ -> false

(* Whether [other] has the record type, at the parameters of the slot. *)
let is_record { e; ctx; slot; data } other =
  let core = e.core in
  is_live ctx other
  &&
  match Eval.force core (Context.slot_type ctx other) with
  | Term.VDef (owner, []) -> owner = data
  | Term.VDef (owner, arguments)
    when owner = data && Term.rewrite_rules_for core owner = [] -> (
      match Eval.force core (Context.slot_type ctx slot) with
      | Term.VDef (id, original)
        when id = owner
             && List.compare_length_with arguments
                  (Term.datatype_info core data).parameters
                = 0 ->
          same_parameters core ctx ~before:(min slot other) original arguments
      | _ -> false)
  | _ -> false

(* What one field of the record holds. *)
type field = Unchanged | Changed | Unknown

let compare_field ({ e; ctx; slot; _ } as occurrence) index projection input =
  match Eval.force e.core (Eval.force_operand e.core input) with
  | Term.VRigid (other, [ Term.EProj (i, p) ])
    when i = index && p = projection && is_record occurrence other ->
      if slot = other then Unchanged else Changed
  | Term.VRigid (other, []) when other <> slot && is_live ctx other -> Changed
  | _ -> Unknown

(* The projections of the slot, when some field is its own projection and
   another one is not. *)
let expand ({ e; slot; data; _ } as occurrence) fields =
  let core = e.core in
  let info = Term.datatype_info core data in
  let rec project index ~copied ~changed expanded = function
    | [] when index < 0 && copied && changed -> Some (List.rev expanded)
    | input :: rest when index >= 0 -> (
        Term.tick core;
        let projection = info.projections.(index) in
        let next = project (index - 1) in
        let field = Term.VRigid (slot, [ Term.EProj (index, projection) ]) in
        let expanded = { Term.operand_raw = field } :: expanded in
        if
          Term.irrelevant_field info index
          || Session.Ids.mem e.session.erased projection
          || Term.rewrite_rules_for core projection <> []
        then None
        else
          match compare_field occurrence index projection input with
          | Unchanged -> next ~copied:true ~changed expanded rest
          | Changed -> next ~copied ~changed:true expanded rest
          | Unknown -> None)
    | _ -> None
  in
  project
    (Array.length info.projections - 1)
    ~copied:false ~changed:false [] fields

(* A partially refined eta record can still contain its own unchanged
   projections. Compare the fields only if every such occurrence is the
   original projection at that position. A call or mismatched projection
   stays with the ordinary occurs check. *)
let partial_eta (e : Session.state) ctx slot value =
  let core = e.core in
  match value with
  | Term.VCon (id, fields) when not (Options.without_k e.options) ->
      let data = (Session.constructor_of e id).datatype in
      let occurrence = { e; ctx; slot; data } in
      if
        is_record occurrence slot && Term.eta_record core data
        && Term.rewrite_rules_for core id = []
      then
        Option.map
          (fun fields -> Term.VCon (id, fields))
          (expand occurrence fields)
      else None
  | _ -> None
