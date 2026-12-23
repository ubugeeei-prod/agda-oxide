(* Pairs whose components an indexed split fixes with constructors over other
   variables. The arguments of a constructor determine the indices of a later
   witness, so that only the free components need an argument. *)

type scope = Pair_slots.scope
type pair = Pair_slots.pair

let head, tail, is_plain, is_pair, eta_pair =
  Pair_slots.(head, tail, is_plain, is_pair, eta_pair)

let is_bound, tail_path, pair_first =
  Pair_slots.(is_bound, tail_path, pair_first)

(* The projections of a chain of pairs. *)
type path = { first : int; second : int }

(* The index of a witness may be an earlier projection already passed
   to the meta. Its other argument must be a fresh bound variable. *)
let is_projected_argument (scope : scope) (pair : pair) path ~index
    (value : Term.value) =
  match value with
  | VCon
      ( _,
        [
          { operand_raw = VRigid (fresh, []) };
          { operand_raw = VRigid (source, EProj (0, field) :: rest) };
        ] )
    when source = pair.slot && field = path.first && fresh > pair.slot
         && fresh < scope.level
         && tail_path scope.core path.second index rest ->
      is_bound scope fresh
  | _ -> false

(* Only drop the witness if the exact free suffix follows it. *)
let is_projected_witness (scope : scope) (pair : pair) path ~index ~depth
    (fields : Term.operand list) =
  match fields with
  | [ { operand_raw = VRigid (slot, suffix) }; left ] ->
      slot = pair.slot
      && tail_path scope.core path.second depth suffix
      && is_projected_argument scope pair path ~index left.operand_raw
  | _ -> false

(* An index [c x] or [c k x], where [x] is newer than the pair and the shared
   outer index [k] is older. *)
type index = { constructor : int; fresh : int; outer : int option }

let index_of (scope : scope) (pair : pair) (cell : Term.operand) =
  match cell.operand_raw with
  | VCon (constructor, { operand_raw = VRigid (fresh, []) } :: rest)
    when fresh > pair.slot && is_bound scope fresh -> (
      match rest with
      | [] -> Some { constructor; fresh; outer = None }
      | [ { operand_raw = VRigid (outer, []) } ]
        when outer < pair.slot && is_bound scope outer ->
          Some { constructor; fresh; outer = Some outer }
      | _ -> None)
  | _ -> None

(* Splitting [View t u] in [(a , t , u , rest)] can fix both
   indices to the same constructor applied to fresh variables, with
   an optional shared outer index. Only pass the original projection
   of [rest], returned with the projection that leads to it. The caller
   handles [a] separately. *)
let view_tail (scope : scope) (pair : pair) (value : Term.value) =
  let core = scope.core in
  match value with
  | VCon
      ( nested,
        [
          {
            operand_raw =
              VCon
                ( inner,
                  [
                    { operand_raw = VRigid (slot, EProj (1, second) :: rest) };
                    next;
                  ] );
          };
          left;
        ] )
    when nested = pair.constructor && is_plain core && inner = pair.constructor
         && slot = pair.slot
         && eta_pair core pair.constructor second
         && tail_path core second 2 rest -> (
      match (index_of scope pair left, index_of scope pair next) with
      | Some t, Some u
        when t.constructor = u.constructor
             && t.fresh <> u.fresh && t.outer = u.outer ->
          let tail = tail second in
          Some (second, tail (tail (tail pair.variable)))
      | _ -> None)
  | _ -> None

(* An equality split can have replaced an index by a closed tag. *)
let is_rigid (scope : scope) (pair : pair) (argument : Term.operand) =
  Term.tick scope.core;
  match argument.operand_raw with
  | VCon (_, []) -> true
  | VRigid (slot, []) -> slot <> pair.slot && is_bound scope slot
  | _ -> false

let are_nested_indices (scope : scope) pair arguments =
  let is_nested (argument : Term.operand) =
    Term.tick scope.core;
    match argument.operand_raw with
    | VCon (_, (_ :: _ as fields)) -> List.for_all (is_rigid scope pair) fields
    | _ -> false
  in
  List.for_all is_nested arguments

(* Count the leading indices up to the first free field, and read the
   projections from that field. *)
let rec leading_indices (scope : scope) (pair : pair) depth (value : Term.value)
    =
  match value with
  | VCon (id, [ right; left ]) when depth < 8 && id = pair.constructor -> (
      Term.tick scope.core;
      match left.operand_raw with
      | VRigid (slot, EProj (0, first) :: EProj (1, second) :: _)
        when slot = pair.slot
             && is_pair scope.core pair.constructor ~first ~second ->
          Some (depth, { first; second })
      | VCon _ -> leading_indices scope pair (depth + 1) right.operand_raw
      | _ -> None)
  | _ -> None

(* Whether [value] is the head of the pair after [depth] tails, unchanged. *)
let is_free_head (scope : scope) (pair : pair) path ~depth (value : Term.value)
    =
  match value with
  | VRigid (slot, EProj (0, field) :: rest) ->
      slot = pair.slot && field = path.first
      && tail_path scope.core path.second depth rest
  | _ -> false

let is_free_tail (scope : scope) (pair : pair) path ~depth (value : Term.value)
    =
  match value with
  | VRigid (slot, rest) ->
      slot = pair.slot && tail_path scope.core path.second depth rest
  | _ -> false

(* Apply [fn] to the free heads between [count] indices and their [count]
   witnesses, and to the tail after these. Each index must have a
   corresponding constructor after the free run. *)
let apply_after_indices (scope : scope) (pair : pair) path ~count fn value =
  let tail = tail path.second in
  let rec walk depth ~witnesses applied prefix (value : Term.value) =
    match value with
    | VCon (id, [ right; left ]) when id = pair.constructor && depth < 8 -> (
        Term.tick scope.core;
        match left.operand_raw with
        | free
          when witnesses = count && is_free_head scope pair path ~depth free ->
            walk (depth + 1) ~witnesses
              (Term.App (applied, head path.first prefix))
              (tail prefix) right.operand_raw
        | VCon (_, (_ :: _ as fields))
          when List.for_all (is_rigid scope pair) fields ->
            let witnesses =
              if depth < count then witnesses else witnesses - 1
            in
            if witnesses > 0 then
              walk (depth + 1) ~witnesses applied (tail prefix)
                right.operand_raw
            else finish depth applied (tail prefix) right.operand_raw
        | _ -> None)
    | _ -> None
  and finish depth applied suffix (value : Term.value) =
    match value with
    | VCon (nested, fields)
      when depth + 2 <= 8
           && nested = pair.constructor && depth > count
           && is_projected_witness scope pair path ~index:count
                ~depth:(depth + 2) fields ->
        Some (Term.App (applied, tail suffix))
    | _ when is_free_tail scope pair path ~depth:(depth + 1) value ->
        Some (Term.App (applied, suffix))
    | _ -> None
  in
  walk 1 ~witnesses:count fn (tail pair.variable) value

(* Splitting a view of two endpoints can fix both witnesses
   while leaving the endpoints and the intervening fields free. *)
let apply_between_witnesses (scope : scope) (pair : pair) path fn value =
  let tail = tail path.second in
  let rec walk depth applied prefix (value : Term.value) =
    match value with
    | VCon (id, [ right; left ]) when id = pair.constructor && depth <= 6 -> (
        Term.tick scope.core;
        if is_free_head scope pair path ~depth left.operand_raw then
          walk (depth + 1)
            (Term.App (applied, head path.first prefix))
            (tail prefix) right.operand_raw
        else
          match right.operand_raw with
          | VCon (nested, fields)
            when depth > 2 && nested = pair.constructor
                 && is_projected_argument scope pair path ~index:1
                      left.operand_raw
                 && is_projected_witness scope pair path ~index:2
                      ~depth:(depth + 2) fields ->
              Some (Term.App (applied, tail (tail prefix)))
          | _ -> None)
    | _ -> None
  in
  walk 1 fn (tail pair.variable) value

(* An indexed split can fix the first head and a later witness
   with constructors over the other bound variables. Keep the free
   projections between them and the exact suffix after the witness.
   Abandon the entire decomposition on an unfamiliar component. *)
let apply (scope : scope) (pair : pair) fn arguments value =
  let applied =
    if not (is_plain scope.core) then None
    else
      match leading_indices scope pair 1 value with
      | Some (count, path) when List.for_all (is_rigid scope pair) arguments ->
          apply_after_indices scope pair path ~count fn value
      | Some (1, path) when are_nested_indices scope pair arguments ->
          apply_between_witnesses scope pair path fn value
      | _ -> (
          match view_tail scope pair value with
          | Some (_, suffix) when are_nested_indices scope pair arguments ->
              Some (Term.App (fn, suffix))
          | _ -> None)
  in
  Option.value applied ~default:(Term.App (fn, pair.variable))
