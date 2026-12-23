(* An equation between a projection of an eta record and a value determines
   that field and leaves the others open. Each operation decides whether the
   value may fill the field, and returns the record to put in the slot. *)

let depends_through_types, eta_record_field, replace_eta_field =
  Index_fields.(depends_through_types, eta_record_field, replace_eta_field)

type equation = {
  state : Session.state;
  ctx : Session.ctx;
  domain : Term.value option;  (** The type of the equation, when known. *)
  slot : int;
  field : int;
  projection : int;
  replacement : Term.value;
}

let slot_value equation =
  Context.slot_value equation.state.core equation.ctx equation.slot

let convertible equation =
  Unify.convertible equation.state.core equation.ctx.level

let fits_domain equation type_ =
  Option.fold ~none:true ~some:(convertible equation type_) equation.domain

let relevant_slot (ctx : Session.ctx) slot =
  let binder = Context.slot_binder ctx slot in
  not (binder.Term.erased || binder.irrelevant)

let erased equation id = Session.Ids.mem equation.state.session.erased id

(* The declared type of the projected field in this slot. *)
let field_type equation type_ =
  Session.spine_type equation.state type_ (slot_value equation)
    [ Term.EProj (equation.field, equation.projection) ]

(* [compatible] receives the type of the slot. *)
let refine equation ~compatible =
  let { state = e; ctx; slot; field; projection; replacement; _ } = equation in
  let type_ = Eval.force e.core (Context.slot_type ctx slot) in
  match eta_record_field e type_ field projection with
  | Some record when compatible type_ ->
      Some (replace_eta_field e record (slot_value equation) field replacement)
  | _ -> None

(* The replacement is a projection of the slot [other]. *)
let from_projection equation ~other ~other_field ~other_projection =
  let { state = e; ctx; domain; slot; field; projection; _ } = equation in
  refine equation ~compatible:(fun type_ ->
      if field = other_field && projection = other_projection then
        let other_type = Context.slot_type ctx other in
        convertible equation type_ other_type
        || field = 0
           && Index_fields.same_first_field e ctx ~domain slot other projection
                type_ other_type
      else
        let product_field = Index_fields.product_field e ctx in
        match product_field slot field projection with
        | None -> false
        | Some id -> product_field other other_field other_projection = Some id)

(* A closed constructor can determine the first field independently. *)
let from_closed_constructor equation id =
  let e = equation.state in
  refine equation ~compatible:(fun type_ ->
      let info = Session.constructor_of e id in
      relevant_slot equation.ctx equation.slot
      && (not (erased equation equation.projection || erased equation id))
      && info.Term.fields = 0
      &&
      match Session.datatype_of e info.datatype with
      | Some { Term.record = false; indices = 0; _ } -> (
          match field_type equation type_ with
          | None -> false
          | Some field_type -> (
              match Eval.force e.core field_type with
              | Term.VDef (data, _) when data = info.datatype ->
                  fits_domain equation field_type
              | _ -> false))
      | _ -> false)

(* An equation can determine a projection of an eta record without
   determining its other fields. Earlier projections may occur both
   in the solution and in the types of its free variables. *)
let from_value equation =
  let { state = e; ctx; slot; field; projection; replacement; _ } = equation in
  let has_type expected =
    match replacement with
    | Term.VLam (binder, body) ->
        field = 0 && Index_fields.constant_field e ctx expected binder body
    | Term.VCon (id, fields) ->
        Index_fields.constructor_fits_field e ctx expected id fields
    | _ ->
        Option.fold ~none:false
          ~some:(convertible equation expected)
          (Session.type_of e ctx replacement)
  in
  let independent () =
    let term = Eval.quote e.core ctx.level replacement in
    not
      (Index_parameters.blocked e ctx.level slot field term
      || depends_through_types ~before_field:field e ctx slot term)
  in
  refine equation ~compatible:(fun type_ ->
      relevant_slot ctx slot
      && (not (erased equation projection))
      &&
      match field_type equation type_ with
      | None -> false
      | Some expected ->
          fits_domain equation expected
          && has_type expected && independent ()
          && Metas.usable_index_solution ~expected e ctx slot replacement)

(* The function slot of [f x] has the type [A → Carrier (first slot)], and
   neither the function's domain nor its argument depends on the slot. *)
let maps_into_carrier equation ~fn ~argument ~carrier expected =
  let { state = e; ctx; slot; projection = first; replacement; _ } = equation in
  let independent value =
    let term = Eval.quote e.core ctx.level value in
    not (Session.term_has_meta e term || depends_through_types e ctx slot term)
  in
  match Eval.force e.core (Context.slot_type ctx fn) with
  | Term.VPi ({ Term.erased = false; irrelevant = false; _ }, input, closure) ->
      let codomain =
        Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
      in
      (match Eval.force e.core codomain with
      | Term.VRigid (owner, [ Term.EProj (0, outer); Term.EProj (0, inner) ]) ->
          owner = slot && outer = carrier && inner = first
      | _ -> false)
      && Unify.convertible e.core (ctx.level + 1) expected codomain
      && fits_domain equation expected
      && independent input
      && independent (Eval.force_operand e.core argument)
      && Metas.usable_index_solution ~expected e ctx slot replacement
  | _ -> false

(* In [point (base n) = f x], the type of [f] may end in
   [Carrier (base n)]. This projection precedes the point in
   the inner eta telescope. Check the codomain under a fresh
   variable and require both input and argument to be independent
   of [n]. Rebuild [base n] with its original carrier, then let
   [refine] retain the outer structure at the new point.

   [equation] projects [base]. Its replacement is the call [f x]. *)
let from_point equation ~point ~fn ~argument =
  let { state = e; ctx; slot; projection = first; replacement; _ } = equation in
  let live = Index_parameters.relevant_field e in
  let old = slot_value equation in
  let base_type =
    Option.map (Eval.force e.core)
      (field_type equation (Context.slot_type ctx slot))
  in
  match (old, base_type) with
  | Term.VRigid (owner, []), Some (Term.VDef (data, _) as base_type)
    when owner = slot && relevant_slot ctx slot && relevant_slot ctx fn
         && live first && live point -> (
      match Session.datatype_of e data with
      | Some
          {
            Term.record = true;
            eta = true;
            defined = true;
            projections = [| carrier; last |];
            constructors = [| pack |];
            irrelevant = [| false; false |];
            _;
          }
        when last = point && live carrier && live pack ->
          let base = Eval.project e.core old 0 first in
          let saved = Eval.project e.core base 0 carrier in
          let rebuilt =
            Term.VCon
              ( pack,
                [
                  { Term.operand_raw = replacement };
                  { Term.operand_raw = saved };
                ] )
          in
          refine { equation with replacement = rebuilt } ~compatible:(fun _ ->
              Option.fold ~none:false
                ~some:(maps_into_carrier equation ~fn ~argument ~carrier)
                (Session.spine_type e base_type base [ Term.EProj (1, point) ]))
      | _ -> None)
  | _ -> None
