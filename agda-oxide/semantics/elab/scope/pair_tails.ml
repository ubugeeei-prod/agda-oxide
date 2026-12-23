(* The free tail of a pair whose heads are copied from earlier parameters. *)

type scope = Pair_slots.scope
type pair = Pair_slots.pair

let head, tail = Pair_slots.(head, tail)
let is_plain, is_pair, eta_pair = Pair_slots.(is_plain, is_pair, eta_pair)

let is_bound, is_unrefined, tail_path =
  Pair_slots.(is_bound, is_unrefined, tail_path)

(* A match on the last two components of [(x , y) , z] copies
   both from one earlier pair. That pair is already a parameter.
   Pass only the independent first projection to a fresh typed meta. *)
let copied_suffix (scope : scope) (pair : pair) ~nested ~source ~second
    (fields : Term.operand list) =
  let core = scope.core in
  match fields with
  | [
   { operand_raw = VRigid (copied, [ EProj (1, last); EProj (0, outer) ]) };
   { operand_raw = VRigid (owner, [ EProj (0, inner); EProj (0, first) ]) };
  ]
    when owner = pair.slot && copied = source && source < owner && outer = first
         && is_plain core
         && is_pair core pair.constructor ~first ~second
         && is_pair core nested ~first:inner ~second:last
         && is_unrefined scope source ->
      head inner (head first pair.variable)
  | _ -> pair.variable

(* A later split of [(p , q , refl , refl , rest)] may leave a
   prefix of arguments and the final field bound. Every newer argument
   must be an unchanged variable in that very tuple, in order. An
   additional binder or a repeated field keeps the original spine. *)
let split_fields (scope : scope) (pair : pair) =
  let core = scope.core and level = scope.level in
  let constructor = pair.constructor in
  (* The newer arguments not yet found in the tuple, as a set of bits. *)
  let bit slot = 1 lsl (level - 1 - slot) in
  let is_nullary id =
    id >= 0 && id < core.global_count
    &&
    match (Term.global core id).definition with
    | Constructor { fields = 0; _ } -> true
    | _ -> false
  in
  let rec fields depth previous slots (value : Term.value) =
    Term.tick core;
    match value with
    | VCon (id, [ rest; { operand_raw = VRigid (slot, []) } ])
      when depth < 4 && id = constructor && previous < slot && slot < level
           && slots land bit slot <> 0 ->
        fields (depth + 1) slot (slots lxor bit slot) rest.operand_raw
    | VCon
        ( id,
          [
            {
              operand_raw =
                VCon
                  ( nested,
                    [
                      { operand_raw = VRigid (slot, []) };
                      { operand_raw = VCon (proof, []) };
                    ] );
            };
            { operand_raw = VCon (other, []) };
          ] ) ->
        id = constructor && nested = constructor && proof = other
        && previous < slot && slot < level
        && slots = bit slot
        && is_nullary proof
    | _ -> false
  in
  let rec newer_arguments slot slots bound (env : Term.operand list) =
    Term.tick core;
    match (bound, env) with
    | false :: _, cell :: _ when slot = pair.slot + 1 ->
        fields 0 slot slots cell.operand_raw
    | false :: bound, _ :: env when slot > pair.slot + 1 ->
        newer_arguments (slot - 1) slots bound env
    | true :: bound, { operand_raw = VRigid (level, []) } :: env
      when slot > pair.slot + 1 && level = slot ->
        newer_arguments (slot - 1) (slots lor bit slot) bound env
    | _ -> false
  in
  let width = level - 1 - pair.slot in
  width >= 2 && width <= 24 && is_plain core
  && newer_arguments (level - 1) 0 scope.bound scope.env

(* A split can define later slots, such as both proofs of equality.
   Keep the whole pair under a new binder, including a hidden
   argument inserted for a projected function. *)
let is_last_bound (scope : scope) (pair : pair) =
  let rec all_defined remaining bound =
    remaining = 0
    ||
    match bound with
    | false :: rest ->
        Term.tick scope.core;
        all_defined (remaining - 1) rest
    | _ -> false
  in
  all_defined (scope.level - 1 - pair.slot) scope.bound

(* Take the tail once for each of [count] further projections. *)
let rec take_tails second count term (spine : Term.elim list) :
    Term.term or_null =
  match spine with
  | [] when count = 0 -> This term
  | EProj (1, projection) :: rest when count > 0 && projection = second ->
      take_tails second (count - 1) (tail second term) rest
  | _ -> Null

(* A copied parameter and further constructor splits fix [depth] consecutive
   pair heads, the last one copied from [source]. Preserve the canonical free
   tail in the typed spine. *)
let parameter_tail (scope : scope) (pair : pair) ~depth ~source
    (right : Term.value) : Term.term or_null =
  let core = scope.core in
  let is_copied slot = slot < pair.slot && is_unrefined scope slot in
  let rec follow depth (value : Term.value) : Term.term or_null =
    match value with
    | VCon
        ( nested,
          [
            { operand_raw = VRigid (_, [ _; _ ]) as rest };
            { operand_raw = VRigid (slot, []) };
          ] )
      when depth = 1 && nested = pair.constructor && slot <> source
           && (is_last_bound scope pair || split_fields scope pair)
           && is_copied slot ->
        follow 2 rest
    | VCon (nested, [ rest; { operand_raw = VCon _ } ])
      when depth < 4 && nested = pair.constructor ->
        follow (depth + 1) rest.operand_raw
    | VRigid (slot, EProj (1, second) :: rest)
      when slot = pair.slot && is_plain core
           && eta_pair core pair.constructor second
           && is_copied source ->
        take_tails second (depth - 1) (tail second pair.variable) rest
    | _ -> Null
  in
  follow depth right

(* When matching copied indices of two pairs, the source already
   supplies the fixed heads. Keep the exact free suffix of the second
   argument. A masked or refined source cannot supply the original pair. *)
let copied_heads (scope : scope) (pair : pair) fn (value : Term.value) =
  let core = scope.core in
  let ordinary () = Term.App (fn, pair.variable) in
  let rec skip_heads ~source ~first ~second depth suffix (value : Term.value) =
    match value with
    | VCon
        ( nested,
          [ rest; { operand_raw = VRigid (slot, EProj (0, field) :: path) } ] )
      when nested = pair.constructor && slot = source && field = first
           && depth < 8
           && tail_path core second depth path ->
        Term.tick core;
        skip_heads ~source ~first ~second (depth + 1) (tail second suffix)
          rest.operand_raw
    | VRigid (slot, path)
      when slot = pair.slot && depth >= 3 && tail_path core second depth path ->
        Term.App (fn, suffix)
    | _ -> ordinary ()
  in
  match value with
  | VCon
      ( constructor,
        [
          {
            operand_raw =
              VCon
                ( _,
                  [ _; { operand_raw = VRigid (_, [ _; EProj (1, second) ]) } ]
                );
          };
          { operand_raw = VRigid (source, [ EProj (0, first) ]) };
        ] )
    when source < pair.slot && is_plain core
         && is_pair core constructor ~first ~second
         && is_unrefined scope source ->
      skip_heads ~source ~first ~second 0 pair.variable value
  | _ -> ordinary ()
