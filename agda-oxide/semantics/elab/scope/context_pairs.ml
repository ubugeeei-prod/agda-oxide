(* Choose the arguments of a new metavariable for a slot that a split has
   refined to a pair. Pass the projections that are still free: the computed
   components would make the spine a non-pattern. *)

type scope = Pair_slots.scope
type pair = Pair_slots.pair

let head, tail, is_plain, is_pair, eta_pair =
  Pair_slots.(head, tail, is_plain, is_pair, eta_pair)

let tail_path, supplied_head = Pair_slots.(tail_path, supplied_head)

(* {2 Pairs whose first component is free} *)

(* A witness for the first free index can follow a sequence of
   independent heads. Keep those heads and the remaining tail. *)
let apply_before_witness (scope : scope) (pair : pair) path heads constructor
    fields =
  let { Indexed_pairs.first; second } = path in
  let rec walk depth applied prefix constructor (fields : Term.operand list) =
    Term.tick scope.core;
    if constructor <> pair.constructor then heads
    else
      match fields with
      | [
       { operand_raw = VCon (next, rest) };
       { operand_raw = VRigid (slot, EProj (0, field) :: spine) };
      ]
        when depth < 7 && slot = pair.slot && field = first
             && tail_path scope.core second depth spine ->
          walk (depth + 1)
            (Term.App (applied, head first prefix))
            (tail second prefix) next rest
      | _
        when Indexed_pairs.is_projected_witness scope pair path ~index:0
               ~depth:(depth + 1) fields ->
          Term.App (applied, tail second prefix)
      | _ -> heads
  in
  walk 2 heads (tail second (tail second pair.variable)) constructor fields

(* Both [p.fst] and [p.snd.fst] are free, and [constructor] with [fields] has
   replaced [p.snd.snd]. [heads] is applied to the two. *)
let apply_after_heads (scope : scope) (pair : pair) path heads constructor
    (fields : Term.operand list) =
  let { Indexed_pairs.first; second } = path in
  let parameter_tail = Pair_tails.parameter_tail scope pair in
  match fields with
  (* A copied field of an earlier bound parameter is already available
     through that parameter. Keep only the original free suffix. *)
  | [
      ({ operand_raw = VRigid _ } as right);
      { operand_raw = VRigid (source, [ EProj _ ]) };
    ]
  | [ right; { operand_raw = VRigid (source, []) } ]
    when constructor = pair.constructor -> (
      match parameter_tail ~depth:3 ~source right.operand_raw with
      | Null -> heads
      | This suffix -> Term.App (heads, suffix))
  (* After matching the fourth head, the next index can be
     inferred through the remaining tail. Keep its three
     independent predecessors in order. *)
  | [
   {
     operand_raw =
       VCon (nested, [ right; { operand_raw = VRigid (source, []) } ]);
   };
   {
     operand_raw =
       VRigid (slot, [ EProj (0, field); EProj (1, middle); EProj (1, root) ]);
   };
  ]
    when constructor = pair.constructor
         && nested = pair.constructor && slot = pair.slot && field = first
         && middle = second && root = second -> (
      match parameter_tail ~depth:4 ~source right.operand_raw with
      | Null -> heads
      | This suffix ->
          let third = head first (tail second (tail second pair.variable)) in
          Term.App (Term.App (heads, third), suffix))
  | _ -> apply_before_witness scope pair path heads constructor fields

(* A refinement can leave [p.fst] and either head or tail of [p.snd]
   independent. Pass the surviving heads and any free tail after a copied
   index. Existing metas retain their original argument list. *)
let apply_from_head (scope : scope) (pair : pair) ~first fn
    (fields : Term.operand list) =
  let core = scope.core in
  let applied = Term.App (fn, head first pair.variable) in
  let is_pair_with second = is_pair core pair.constructor ~first ~second in
  match fields with
  | [
   {
     operand_raw =
       VCon
         ( nested,
           [
             {
               operand_raw =
                 VRigid (slot, [ EProj (1, last); EProj (1, second) ]);
             };
             { operand_raw = VLam _ | VCon (_, _ :: _) };
           ] );
   };
   _;
  ]
    when slot = pair.slot && is_plain core && is_pair_with second
         && eta_pair core nested last ->
      Term.App (applied, tail last (tail second pair.variable))
  | [
   {
     operand_raw =
       VCon
         ( nested,
           [
             { operand_raw = VCon (constructor, rest) };
             {
               operand_raw =
                 VRigid (slot, [ EProj (0, field); EProj (1, second) ]);
             };
           ] );
   };
   _;
  ]
    when slot = pair.slot && nested = pair.constructor && field = first
         && is_plain core && is_pair_with second ->
      let heads = Term.App (applied, head first (tail second pair.variable)) in
      apply_after_heads scope pair { first; second } heads constructor rest
  (* After [refl] fixes [t] in [(a , t , rest)], solving the
     next equality can still require a projection of [rest]. *)
  | [
   {
     operand_raw =
       VCon
         ( nested,
           [
             { operand_raw = VRigid (_, EProj (1, second) :: _) as right };
             { operand_raw = VRigid (source, []) };
           ] );
   };
   _;
  ]
    when nested = pair.constructor && is_pair_with second -> (
      match Pair_tails.parameter_tail scope pair ~depth:2 ~source right with
      | Null -> applied
      | This suffix -> Term.App (applied, suffix))
  | [ right; _ ] -> (
      match Indexed_pairs.view_tail scope pair right.operand_raw with
      | Some (second, suffix) when is_pair_with second ->
          Term.App (applied, suffix)
      | _ -> applied)
  | _ -> applied

(* {2 Pairs whose first component is fixed} *)

(* A rigid blocked call or a newly split nullary head
   fixes the first field. For a constant function require
   a literal constructor body, so no field is captured. *)
let is_fixed_head core ~split_pairs (value : Term.value) =
  match value with
  | VBlocked (_, _, blocker) -> blocker = Term.rigid
  | VCon (_, [])
  | VLam
      ( {
          visibility = Explicit;
          erased = false;
          flat = false;
          irrelevant = false;
          tactic = None;
          transport_levels = Unknown_levels | Closed_levels _;
          _;
        },
        { body = Con _; _ } ) ->
      split_pairs && is_plain core
  | _ -> false

(* After matching both indices, the two copied projections are already
   available through the earlier argument. Only the remaining evidence
   needs an argument of its own. Both pairs have been checked for eta. *)
let are_fixed_indices (scope : scope) (pair : pair) ~second ~nested
    (outer : Term.value) (inner : Term.value) =
  let first_projection constructor =
    let data = (Term.constructor_info scope.core constructor).datatype in
    (Term.datatype_info scope.core data).projections.(0)
  in
  match (outer, inner) with
  | (VCon _ | VLit _), (VCon _ | VLit _) -> true
  | ( VRigid (source, [ EProj (0, first) ]),
      VRigid (other, [ EProj (0, next); EProj (1, parent) ]) ) ->
      source = other && source >= 0 && source < pair.slot && parent = second
      && first = first_projection pair.constructor
      && next = first_projection nested
      && List.nth scope.bound (scope.level - 1 - source)
  | _ -> false

(* The projection of [pair] that is free when its components are [fields], or
   the whole pair. Two pairs are split only if [split_pairs]. *)
let free_projection (scope : scope) (pair : pair) ~split_pairs fn
    (fields : Term.operand list) : Term.term or_null =
  let core = scope.core in
  let constructor = pair.constructor and variable = pair.variable in
  match fields with
  (* A constructor with fields or a local application such as
     [f (inl x)] fixes the first field. Its arguments are in
     the refined context, while the second projection remains
     free. *)
  | [
   { operand_raw = VRigid (owner, [ EProj (1, second) ]) };
   { operand_raw = VCon (_, _ :: _) | VRigid (_, EApp _ :: _) };
  ]
    when owner = pair.slot ->
      This (tail second variable)
  | [
   { operand_raw = VRigid (source, [ EProj (1, second) ]) };
   { operand_raw = VCon (nested, ([ _; _ ] as fields)) };
  ]
    when split_pairs && source < pair.slot ->
      This (Pair_tails.copied_suffix scope pair ~nested ~source ~second fields)
  | [ right; { operand_raw = VRigid (source, []) } ] when split_pairs -> (
      match
        Pair_tails.parameter_tail scope pair ~depth:1 ~source right.operand_raw
      with
      | Null -> This variable
      | This suffix -> This suffix)
  (* Two refined pairs can share a head. If it is already an
     argument in its own right, only the second pair's tail
     is independent. Never change an existing meta's spine. *)
  | [
   { operand_raw = VRigid (owner, [ EProj (1, second) ]) };
   { operand_raw = VRigid (source, [ EProj (0, first) ]) };
  ]
    when split_pairs && owner = pair.slot && source >= 0 && source < owner
         && is_plain core
         && is_pair core constructor ~first ~second ->
      if supplied_head core (scope.level - 1 - source) first fn then
        This (tail second variable)
      else This variable
  | [ { operand_raw = VRigid (owner, [ EProj (1, second) ]) }; first ]
    when owner = pair.slot
         && is_fixed_head core ~split_pairs first.operand_raw
         && eta_pair core constructor second ->
      This (tail second variable)
  (* A split can fix both first fields of a nested pair, as
     in [(rflₙ , (rflₙ , p.snd.snd))]. Only the innermost
     second projection remains free. *)
  | [
   {
     operand_raw =
       VCon
         ( nested,
           [
             {
               operand_raw =
                 VRigid (owner, [ EProj (1, last); EProj (1, second) ]);
             };
             inner;
           ] );
   };
   outer;
  ]
    when owner = pair.slot && is_plain core
         && eta_pair core constructor second
         && eta_pair core nested last
         && are_fixed_indices scope pair ~second ~nested outer.operand_raw
              inner.operand_raw ->
      This (tail last (tail second variable))
  | _ -> Null

(* {2 Records with fixed fields} *)

(* Whether a field that a split has fixed is built only from constructors,
   literals and other arguments of the metavariable. Look at a bounded part
   of it and answer [false] beyond that, which keeps the whole record. *)
let is_supplied (scope : scope) slot (field : Term.operand) =
  let core = scope.core in
  let rec supplied fuel (field : Term.operand) =
    Term.tick core;
    fuel > 0
    &&
    match Eval.observed core (Eval.force_operand core field) with
    | VLit _ -> true
    | VRigid (source, []) ->
        source <> slot && Pair_slots.is_unrefined scope source
    | VCon (_, fields) -> List.for_all (supplied (fuel - 1)) fields
    | _ -> false
  in
  supplied 8 field

(* A split can fix some fields of a longer eta record, as matching on an
   empty context fixes its length. Pass each field that is still free, as
   Agda does after replacing the variable by its fields: the rebuilt record
   would make the spine a non-pattern. *)
let apply_free_fields (scope : scope) (pair : pair) fn
    (fields : Term.operand list) : Term.term or_null =
  let core = scope.core in
  let data = (Term.constructor_info core pair.constructor).datatype in
  match (Term.global core data).definition with
  | Datatype
      { record = true; eta = true; defined = true; projections; irrelevant; _ }
    when is_plain core
         && List.compare_length_with fields (Array.length projections) = 0
         && not (Array.exists Fun.id irrelevant) ->
      let rec apply index ~fixed fn (fields : Term.operand list) =
        match fields with
        | [] -> if fixed then This fn else Null
        | field :: rest -> (
            Term.tick core;
            let projection = projections.(index) in
            match Eval.observed core (Eval.force_operand core field) with
            | VRigid (owner, [ EProj (position, id) ])
              when owner = pair.slot && position = index && id = projection ->
                apply (index + 1) ~fixed
                  (Term.App (fn, Term.Proj (pair.variable, index, projection)))
                  rest
            | _ when is_supplied scope pair.slot field ->
                apply (index + 1) ~fixed:true fn rest
            | _ -> Null)
      in
      apply 0 ~fixed:false fn (List.rev fields)
  | _ -> Null

(* {2 Slots} *)

(* Whether matching has replaced the second component of a pair. *)
let is_refined (value : Term.value) =
  match value with
  | VBlocked _ | VLit _ | VDef _ | VCon _ | VRigid (_, EApp _ :: _) -> true
  | _ -> false

(* Apply the new metavariable [fn] to [variable], which stands for [slot] and
   has the value [cell]. After refining an eta pair, the first projection can
   be the only free part of this slot. This includes a constructor fixed by
   the split or a local call such as [f x] after matching a
   point-preservation proof on refl. With [split_pairs], a slot can supply
   several projections. *)
let apply_to_slot (scope : scope) ~split_pairs fn ~slot variable cell =
  let core = scope.core in
  match Eval.observed core (Eval.force_operand core cell) with
  | VCon (constructor, fields) as value -> (
      let pair = { Pair_slots.slot; variable; constructor } in
      match fields with
      | _ :: _ :: _ :: _ when split_pairs -> (
          match apply_free_fields scope pair fn fields with
          | This applied -> applied
          | Null -> Term.App (fn, variable))
      | [ second; { operand_raw = VRigid (owner, [ EProj (0, first) ]) } ]
        when owner = slot
             && is_refined second.operand_raw
             && Rename.refined_eta_source core constructor fields = Null ->
          if split_pairs then apply_from_head scope pair ~first fn fields
          else Term.App (fn, head first variable)
      | _ -> (
          match free_projection scope pair ~split_pairs fn fields with
          | This argument -> Term.App (fn, argument)
          | Null when not split_pairs -> Term.App (fn, variable)
          | Null -> (
              match fields with
              | [
               { operand_raw = VCon _ as rest };
               { operand_raw = VCon (_, (_ :: _ as arguments)) };
              ] ->
                  Indexed_pairs.apply scope pair fn arguments rest
              | _ -> Pair_tails.copied_heads scope pair fn value)))
  | _ -> Term.App (fn, variable)
