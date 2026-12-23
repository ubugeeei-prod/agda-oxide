(* Equations on a field of a nested record. Each operation returns the
   outer record with that field replaced. *)

let ( let* ) = Option.bind

let depends_through_types, relevant_slot =
  Index_dependencies.(depends_through_types, relevant_slot)

let constructor_fits_field, eta_record_field, record_field, replace_eta_field =
  Index_fields.
    (constructor_fits_field, eta_record_field, record_field, replace_eta_field)

let agrees (e : Session.state) ctx = Unify.convertible e.core ctx.Context.level

(* Whether a type that may be unknown is the [expected] one. *)
let has_type e ctx expected =
  Option.fold ~none:false ~some:(agrees e ctx expected)

let fits_domain e ctx expected =
  Option.fold ~none:true ~some:(agrees e ctx expected)

(* Prefer a flexible bare variable unless its solution would be cyclic. *)
let prefer_tail e (ctx : Session.ctx) ~flexible slot spine value =
  Index_parameters.tail_shape spine value
  &&
  match value with
  | Term.VCon _ -> true
  | Term.VBlocked _ ->
      Option.is_some (Index_parameters.projected_call e spine value)
  | Term.VRigid (x, [ Term.EProj _ ]) -> x >= 0 && x < slot
  | Term.VRigid (x, []) ->
      x <> slot
      && (x < flexible
         || depends_through_types e ctx x (Term.Var (ctx.level - 1 - slot)))
  | _ -> false

(* The projections of a path of second components, outermost first. *)
let second_components e spine =
  let rec path reversed = function
    | [] -> Some reversed
    | Term.EProj (1, projection) :: rest
      when Index_parameters.relevant_field e projection ->
        Term.tick e.core;
        path (projection :: reversed) rest
    | _ -> None
  in
  path [] spine

let pair_with_field (e : Session.state) type_ field projection =
  let* record = eta_record_field e (Eval.force e.core type_) field projection in
  if Array.length record.projections = 2 then Some record else None

(* Whether the replacement has the type of the first field. *)
let fits_first_field (e : Session.state) ctx expected spine replacement =
  match replacement with
  | Term.VCon (id, fields) -> constructor_fits_field e ctx expected id fields
  | Term.VRigid (x, []) -> agrees e ctx expected (Context.slot_type ctx x)
  | Term.VRigid (_, Term.EProj _ :: _) | Term.VBlocked _ ->
      has_type e ctx expected
        (Index_parameters.projected_type e ctx
           (record_field ~refine:false e)
           spine replacement)
  | _ -> false

(* Whether the replacement neither has metavariables nor depends on the
   slot. [before_tail] is the length of the path to the field. *)
let is_independent (e : Session.state) ctx ?before_tail slot replacement =
  let term = Eval.quote e.core ctx.Context.level replacement in
  not
    (Session.term_has_meta e term
    || depends_through_types ?before_tail e ctx slot term)

(* The pair that the second components lead to, with its type and the pairs
   around it. *)
let rec descend (e : Session.state) type_ value parents = function
  | [] -> Some (type_, value, parents)
  | projection :: rest ->
      Term.tick e.core;
      let* record = pair_with_field e type_ 1 projection in
      let* tail =
        Session.spine_type e type_ value [ Term.EProj (1, projection) ]
      in
      descend e tail
        (Eval.project e.core value 1 projection)
        ((record, value) :: parents)
        rest

(* Read an earlier projection without reconstructing its record.
   Only the dependent pairs rebuilt along the target path require eta. *)
let tail_field (e : Session.state) ctx ~domain slot spine replacement =
  match spine with
  | Term.EProj (0, first) :: tails
    when relevant_slot ctx slot && Index_parameters.relevant_field e first ->
      let* path = second_components e tails in
      let* type_, value, parents =
        descend e
          (Context.slot_type ctx slot)
          (Context.slot_value e.core ctx slot)
          [] path
      in
      let* record = pair_with_field e type_ 0 first in
      let* expected =
        Session.spine_type e type_ value [ Term.EProj (0, first) ]
      in
      let is_nullary =
        match replacement with Term.VCon (_, []) -> true | _ -> false
      in
      let fits = fits_first_field e ctx expected spine replacement in
      if
        fits_domain e ctx expected domain
        && fits
        && (is_nullary
           || is_independent e ctx ~before_tail:(List.length parents) slot
                replacement)
        && Metas.usable_index_solution ~expected e ctx slot replacement
      then
        let rebuild tail (record, parent) =
          replace_eta_field e record parent 1 tail
        in
        Some
          (List.fold_left rebuild
             (replace_eta_field e record value 0 replacement)
             parents)
      else None
  | _ -> None

let is_explicit (b : Term.binder) =
  b.visibility = Term.Explicit && not (b.erased || b.irrelevant)

(* Whether the relation, whose type is [source], gives a value of [target]
   when each input is mapped first. Each application must match its domain
   at the fresh argument, including the dependent second input. *)
let rec reindexes core ~map ~map_type ~inputs level target source =
  Term.tick core;
  if inputs = 0 then Unify.convertible core level target source
  else
    match (Eval.force core target, Eval.force core source, map_type) with
    | ( Term.VPi (a, input, result),
        Term.VPi (b, image, body),
        Term.VPi (c, from, into) )
      when is_explicit a && is_explicit b && is_explicit c ->
        let fresh = Term.VRigid (level, []) in
        Unify.convertible core level input from
        && Unify.convertible core (level + 1) image
             (Eval.instantiate core into fresh)
        && reindexes core ~map ~map_type ~inputs:(inputs - 1) (level + 1)
             (Eval.instantiate core result fresh)
             (Eval.instantiate core body (Eval.apply core map fresh))
    | _ -> false

(* Reindex a binary relation along one map. Both the relation and
   the map are checked rigid heads. *)
let reindexed_relation (e : Session.state) ctx slot later expected value =
  let core = e.core and level = ctx.Context.level in
  let term = Eval.quote core level value in
  match term with
  | Term.Lam
      ( x,
        Term.Lam
          ( y,
            Term.App
              ( Term.App
                  ( Term.Proj (Term.Proj (Term.Var other, i, first), j, second),
                    Term.App (Term.Var f, Term.Var 1) ),
                Term.App (Term.Var g, Term.Var 0) ) ) )
    when is_explicit x && is_explicit y && other >= 2 && f >= 2 && f = g
         && other < level + 2
         && f < level + 2
         && not (depends_through_types ~before_field:later e ctx slot term) ->
      let map_slot = level + 1 - f and relation_slot = level + 1 - other in
      let map = Context.slot_value core ctx map_slot in
      let map_type = Eval.force core (Context.slot_type ctx map_slot) in
      let relation =
        Term.VRigid
          (relation_slot, [ Term.EProj (j, second); Term.EProj (i, first) ])
      in
      relevant_slot ctx map_slot
      && relevant_slot ctx relation_slot
      && Index_parameters.relevant_field e first
      && Index_parameters.relevant_field e second
      && Option.fold ~none:false
           ~some:(reindexes core ~map ~map_type ~inputs:2 level expected)
           (Session.type_of e ctx relation)
  | _ -> false

(* The field [inner] of the record in the field [outer] of a slot. Fields
   are positions with their projections. *)
type nested = {
  slot : int;
  parent : Term.value;  (** The type of the slot. *)
  value : Term.value;
  outer : int * int;
  inner : int * int;
  expected : Term.value;  (** The type of the inner field. *)
}

(* Whether the replacement can fill the field without a cycle. *)
let fits_nested (e : Session.state) ctx nested replacement =
  let { slot; parent; value; outer; inner; expected } = nested in
  let later, outer_id = outer and field, inner_id = inner in
  let is_typed () =
    has_type e ctx expected (Session.type_of e ctx replacement)
  in
  match replacement with
  | Term.VRigid (other, [ (Term.EProj (earlier, projection) as sibling) ]) ->
      field = 0 && slot = other && earlier < later
      && Index_parameters.relevant_field e projection
      && Option.is_some (eta_record_field e parent earlier projection)
      && has_type e ctx expected (Session.spine_type e parent value [ sibling ])
  (* The middle field can lie on either side of a nested pair. *)
  | Term.VRigid (other, [ Term.EProj (i, a); Term.EProj (j, b) ])
    when other < slot && i = field && j = later && a = inner_id && b = outer_id
         && ((i = 0 && j = 1) || (i = 1 && j = 0)) ->
      relevant_slot ctx other
      && agrees e ctx parent (Context.slot_type ctx other)
      && is_typed ()
      && not
           (depends_through_types e ctx slot
              (Eval.quote e.core ctx.Context.level replacement))
  | Term.VDef (id, _) when field = 0 && later = 0 && id >= 0 ->
      Option.is_some (Session.datatype_of e id)
      && (match Eval.force e.core expected with
         | Term.VSort (Term.VUniverse _) -> true
         | _ -> false)
      && is_typed ()
      &&
      let term = Eval.quote e.core ctx.level replacement in
      Term.term_reads (ref 256) 0 term = 0 && not (Session.term_has_meta e term)
  | Term.VLit (Term.Nat _ | Term.Wide_nat _) -> is_typed ()
  | Term.VLam _ when field = 0 && later = 1 ->
      reindexed_relation e ctx slot later expected replacement
  | Term.VCon (id, []) -> constructor_fits_field e ctx expected id []
  | Term.VCon (id, fields) ->
      (* Reject dependencies through the types of fresh fields. *)
      constructor_fits_field e ctx expected id fields
      && is_independent e ctx slot replacement
  | _ -> false

(* Renew both telescopes when solving a nested field. *)
let nested_eta_refinement (e : Session.state) ctx ~domain slot
    ((later, outer_id) as outer) ((field, inner_id) as inner) replacement =
  if
    not
      (relevant_slot ctx slot
      && Index_parameters.relevant_field e outer_id
      && Index_parameters.relevant_field e inner_id)
  then None
  else
    let field_type type_ value (index, projection) =
      Session.spine_type e type_ value [ Term.EProj (index, projection) ]
    in
    let parent = Eval.force e.core (Context.slot_type ctx slot) in
    let* outer_record = eta_record_field e parent later outer_id in
    let value = Context.slot_value e.core ctx slot in
    let* base = field_type parent value outer in
    let base = Eval.force e.core base in
    let* inner_record = eta_record_field e base field inner_id in
    let inner_value = Eval.project e.core value later outer_id in
    let* expected = field_type base inner_value inner in
    if
      fits_domain e ctx expected domain
      && fits_nested e ctx
           { slot; parent; value; outer; inner; expected }
           replacement
      && Metas.usable_index_solution ~expected e ctx slot replacement
    then
      replace_eta_field e inner_record inner_value field replacement
      |> replace_eta_field e outer_record value later
      |> Option.some
    else None
