(* The fields of a record in an index: which of them an equation may
   replace, and the record with that field replaced. *)

let depends_through_types, relevant_slot =
  Index_dependencies.(depends_through_types, relevant_slot)

(* A parameterless eta product with independent global field types
   allows replacement by a different projection. Check all binders. *)
let product_field e ctx slot field projection =
  if not (relevant_slot ctx slot) then None
  else
    match Eval.force e.Session.core (Context.slot_type ctx slot) with
    | Term.VDef (data, []) -> (
        match Session.datatype_of e data with
        | Some
            {
              Term.record = true;
              Term.eta = true;
              Term.projections;
              Term.constructors = [| constructor |];
              _;
            }
          when field < Array.length projections
               && projections.(field) = projection ->
            let rec domain i selected = function
              | Term.Pi
                  ( { Term.irrelevant = false; Term.erased = false; _ },
                    Term.Def id,
                    rest ) ->
                  Term.tick e.core;
                  domain (i + 1) (if i = field then Some id else selected) rest
              | Term.Def result
                when result = data && i = Array.length projections ->
                  selected
              | _ -> None
            in
            domain 0 None (Term.global e.core constructor).Term.type_
        | _ -> None)
    | _ -> None

(* Two instances of an eta record can have the same first field type
   and different families for the remaining fields. Project each type
   at its own parameters. No earlier field is needed for this domain. *)
let same_first_field (e : Session.state) ctx ~domain slot other projection left
    right =
  match (left, Eval.force e.core right) with
  | Term.VDef (data, _), Term.VDef (other_data, _)
    when data = other_data && relevant_slot ctx slot && relevant_slot ctx other
         && not (Session.Ids.mem e.session.erased projection) -> (
      let field_type slot type_ =
        Session.spine_type e type_
          (Context.slot_value e.core ctx slot)
          [ Term.EProj (0, projection) ]
      in
      match (field_type slot left, field_type other right) with
      | Some a, Some b ->
          Unify.convertible e.core ctx.Context.level a b
          && Option.fold ~none:true
               ~some:(Unify.convertible e.core ctx.level a)
               domain
          && not
               (depends_through_types e ctx slot
                  (Term.Var (ctx.level - 1 - other)))
      | _ -> false)
  | _ -> false

let record_field ~refine e type_ field projection =
  match type_ with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some { Term.record = true; eta; projections; irrelevant; _ } as record
        when (eta || not refine)
             && field < Array.length projections
             && projections.(field) = projection
             && not irrelevant.(field) ->
          record
      | _ -> None)
  | _ -> None

let eta_record_field e t i p = record_field ~refine:true e t i p

let replace_eta_field (e : Session.state) (record : Term.datatype) value field
    replacement =
  let projections = record.projections in
  let constructor = record.constructors.(0) in
  let replacement = { Term.operand_raw = replacement } in
  let rec fields index reversed =
    if index = Array.length projections then reversed
    else (
      Term.tick e.core;
      let operand =
        if index = field then replacement
        else
          let value =
            if record.irrelevant.(index) then Term.VDef (Term.erased, [])
            else Eval.project e.core value index projections.(index)
          in
          { Term.operand_raw = value }
      in
      fields (index + 1) (operand :: reversed))
  in
  let rec replace remaining reversed = function
    | head :: rest when remaining > 0 ->
        Term.tick e.core;
        replace (remaining - 1) (head :: reversed) rest
    | _ :: rest -> List.rev_append reversed (replacement :: rest)
    | [] -> raise (Term.Internal "refined record field")
  in
  let values =
    match value with
    | Term.VCon (id, current) when id = constructor ->
        replace (Array.length projections - 1 - field) [] current
    | _ -> fields 0 []
  in
  Term.VCon (constructor, values)

(* Reconstruct the constructor result at the field's parameters. The
   datatype alone cannot certify a solution when it has indices. *)
let constructor_fits_field (e : Session.state) ctx expected id fields =
  match Eval.force e.core expected with
  | Term.VDef (data, spine) ->
      let info = Session.constructor_of e id in
      info.Term.datatype = data
      && info.fields = List.length fields
      && (not (Session.Ids.mem e.session.erased id))
      && (not (Session.Ids.mem e.session.higher_inductive data))
      &&
      let arguments =
        Context.take info.parameters (Session.arguments_of_spine e spine)
      in
      List.length arguments = info.parameters
      && Unify.convertible e.core ctx.Context.level expected
           (List.fold_left (Session.instantiate_pi e)
              (Term.global e.core id).Term.type_value
              (arguments @ Eval.rev_values e.core fields []))
  | _ -> false

(* Test a constant index under one fresh argument. A closed constructor
   of a parameter-free datatype has a known type even though the lambda
   itself has no inferred head type. *)
let constant_field e ctx expected binder body =
  let st = e.Session.core in
  let relevant (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.erased || b.irrelevant)
  in
  match (body.Term.body, Eval.force st expected) with
  | Term.Con id, Term.VPi (parameter, _, result)
    when relevant binder && relevant parameter && binder.tactic = None -> (
      let fresh = Term.VRigid (ctx.Context.level, []) in
      match Eval.force st (Eval.instantiate st result fresh) with
      | Term.VDef (data, []) as target when data >= 0 -> (
          match Session.datatype_of e data with
          | Some info ->
              info.defined && (not info.record) && info.indices = 0
              && info.parameters = 0
              && constructor_fits_field e ctx target id []
          | None -> false)
      | _ -> false)
  | _ -> false
