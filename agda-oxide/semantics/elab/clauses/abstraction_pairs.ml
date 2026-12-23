(* A pair of an eta record whose two fields are both relevant. *)
type pair = {
  constructor : int;
  projections : int * int;
  first : Term.value;
  second : Term.value;
}

let as_pair (e : Session.state) value =
  let core = e.core in
  let is_relevant id =
    not
      (Session.Ids.mem e.session.irrelevant id
      || Session.Ids.mem e.session.erased id)
  in
  match value with
  | Term.VCon (constructor, [ second; first ]) -> (
      let data = (Term.constructor_info core constructor).Term.datatype in
      match Session.datatype_of e data with
      | Some
          {
            Term.defined = true;
            record = true;
            eta = true;
            projections = [| p; q |];
            irrelevant = [| false; false |];
            constructors = [| only |];
            _;
          }
        when only = constructor && is_relevant constructor && is_relevant p
             && is_relevant q ->
          let first = Eval.force core (Eval.force_operand core first) in
          let second = Eval.force core (Eval.force_operand core second) in
          Some { constructor; projections = (p, q); first; second }
      | _ -> None)
  | _ -> None

(* A pair [((A , a) , f)] at a bound slot, whose carrier [A] is already
   matched, where [a] and [f] are still the projections of the slot. *)
type nested_pair = {
  outer : int;
  inner : int;
  carrier : Term.value;
  witness : Term.value;
  fn : Term.value;
}

let nested_pair (e : Session.state) (ctx : Context.t) slot =
  let ( let* ) = Option.bind in
  let core = e.core in
  let binder = Context.slot_binder ctx slot in
  let* outer = as_pair e (Eval.force core (Context.slot_value core ctx slot)) in
  let* inner = as_pair e outer.first in
  let base, apply = outer.projections and _, point = inner.projections in
  match (inner.first, inner.second, outer.second) with
  | ( (Term.VDef (data, _) as carrier),
      (Term.VRigid (a, [ Term.EProj (1, p); Term.EProj (0, b) ]) as witness),
      (Term.VRigid (x, [ Term.EProj (1, f) ]) as fn) )
    when a = slot && x = slot && p = point && b = base && f = apply && data >= 0
         && (not (binder.erased || binder.irrelevant))
         && Option.is_some (Session.datatype_of e data) ->
      Some
        {
          outer = outer.constructor;
          inner = inner.constructor;
          carrier;
          witness;
          fn;
        }
  | _ -> None

(* Matching a nested carrier fixes the domain of a sibling function.
   Passing the old pair into a with-function would lose the equation.
   Abstract the two surviving fields instead and rebuild the pattern
   variable as a definition in the specialized telescope. *)
let specialized_pair (e : Session.state) (ctx : Context.t) ~flexible =
  let ( let* ) = Option.bind in
  let core = e.core and level = ctx.level and slot = ctx.first_partial in
  if slot < flexible || slot >= level || not (Context.slot_bound ctx slot) then
    None
  else
    let* { outer; inner; carrier; witness; fn } = nested_pair e ctx slot in
    let closed = Eval.quote core level carrier in
    let* evidence = Session.type_of e ctx witness in
    let* domain = Session.type_of e ctx fn in
    match Eval.force core domain with
    | Term.VPi (_, argument, _)
      when Term.term_reads (ref 256) 0 closed = 0
           && (not (Session.term_has_meta e closed))
           && Unify.convertible core level carrier argument ->
        let fields =
          [| Eval.quote core level witness; Eval.quote core level fn |]
        in
        let bind ctx type_ = Session.bind e ctx "" (Term.explicit "") type_ in
        let ctx = bind (bind ctx evidence) domain in
        let pack constructor first slot =
          Term.VCon
            ( constructor,
              [
                { Term.operand_raw = Term.VRigid (slot, []) };
                { Term.operand_raw = first };
              ] )
        in
        let rebuilt = pack outer (pack inner carrier level) (level + 1) in
        Some (Session.refine e ctx ~flexible slot rebuilt, fields)
    | _ -> None
