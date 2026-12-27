include Term_state

(* Peel four applications in source order. The head may itself be an
   application. Match [Def id] there to require exactly four arguments
   to a global. Only the view is local, so callers can reuse every term. *)
type spine4 =
  | Applied4 of
      term @@ global
      * term @@ global
      * term @@ global
      * term @@ global
      * term @@ global
  | Short_spine

let[@inline always] [@zero_alloc] spine4 = function
  | App (App (prefix, third), fourth) -> (
      match prefix with
      | App (App (head, first), second) ->
          exclave_ Applied4 (head, first, second, third, fourth)
      | _ -> Short_spine)
  | _ -> Short_spine

(* Tactics and the two levels live outside the bound variable.
   A binder with no scoped terms is shared. *)
let map_binder_terms (f @ local) binder =
  match (binder.tactic, binder.transport_levels) with
  | None, (Unknown_levels | Closed_levels _) -> binder
  | tactic, levels ->
      let tactic = match tactic with None -> None | Some t -> Some (f t) in
      let transport_levels =
        match levels with
        | Open_levels (d, c) -> Open_levels (f d, f c)
        | _ -> levels
      in
      { binder with tactic; transport_levels }

let binder_uses (test @ local) binder =
  (match binder.tactic with None -> false | Some t -> test t)
  ||
  match binder.transport_levels with
  | Open_levels (d, c) -> test d || test c
  | Unknown_levels | Closed_levels _ -> false

(* Whether [term] has at most [limit] nodes, counting a shared part at every
   place where it occurs. Evaluation visits each of those places. *)
let expands_within ~limit term =
  let remaining = ref limit in
  let rec visit term =
    !remaining > 0
    &&
    (decr remaining;
     match term with
     | Var _ | Def _ | Con _ | Meta _ | Lit _ -> true
     | Lam (_, body) -> visit body
     | Pi (binder, domain, body) ->
         (not (binder_uses (fun term -> not (visit term)) binder))
         && visit domain && visit body
     | App (fn, argument) -> visit fn && visit argument
     | Proj (record, _, _) -> visit record
     | Sort (Universe level | Proposition level | Strict level) -> visit level
     | Sort
         ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
         | Level_universe | Size_universe ) ->
         true)
  in
  visit term

let rec free_in index = function
  | Var other -> index = other
  | Def _ | Con _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> free_in (index + 1) body
  | Pi (binder, domain, body) ->
      binder_uses (free_in index) binder
      || free_in index domain
      || free_in (index + 1) body
  | App (fn, argument) -> free_in index fn || free_in index argument
  | Proj (record, _, _) -> free_in index record
  | Sort (Universe level | Proposition level | Strict level) ->
      free_in index level
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      false

(* Under a binder, the same interval starts one index later. *)
let[@zero_alloc strict] rec free_in_range bound count (term @ local) =
  match term with
  | Var index -> index >= bound && index - bound < count
  | Def _ | Con _ | Meta _ | Lit _
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      false
  | Lam (_, body) -> free_in_range (bound + 1) count body
  | Pi (binder, domain, body) ->
      (match binder.tactic with
      | Some tactic -> free_in_range bound count tactic
      | None -> false)
      || (match binder.transport_levels with
         | Open_levels (d, c) ->
             free_in_range bound count d || free_in_range bound count c
         | _ -> false)
      || free_in_range bound count domain
      || free_in_range (bound + 1) count body
  | App (fn, argument) ->
      free_in_range bound count fn || free_in_range bound count argument
  | Proj (record, _, _) -> free_in_range bound count record
  | Sort (Universe level | Proposition level | Strict level) ->
      free_in_range bound count level

let[@zero_alloc strict] free_in_prefix count (term @ local) =
  count > 0 && free_in_range 0 count term

(* Record the syntactic uses of a long Pi telescope once per application.
   A slot at level [i] is a variable at index [level - 1 - i]. Variables
   bound inside one domain cannot refer to later telescope slots. *)
type occurrence = Absent | Under_meta | Rigid_use | Unindexed

type telescope_uses = {
  mutable suffix : term;
  mutable position : int;
  occurrences : occurrence array;
}

let index_telescope body =
  let exception Limit in
  let rec length n = function
    | Pi (_, _, rest) -> if n >= 32768 then raise Limit else length (n + 1) rest
    | _ -> n
  in
  try
    let count = length 1 body in
    if count < 8 then None
    else
      let occurrences = Array.make count Absent in
      let left = ref 262144 in
      (* Return true exactly for a metavariable head with zero or more
       applications. A projection ends that spine. *)
      let rec visit bound level rigid t =
        if !left = 0 then raise Limit;
        decr left;
        match t with
        | Var index ->
            let i = level - 1 - index in
            if i >= 0 && i < bound then
              if rigid then occurrences.(i) <- Rigid_use
              else if occurrences.(i) = Absent then
                occurrences.(i) <- Under_meta;
            false
        | Meta _ -> true
        | App (fn, arg) ->
            let meta = visit bound level rigid fn in
            ignore (visit bound level (rigid && not meta) arg);
            meta
        | Pi (binder, domain, body) ->
            domain_uses bound level rigid binder domain;
            ignore (visit bound (level + 1) rigid body);
            false
        | Lam (_, body) ->
            ignore (visit bound (level + 1) rigid body);
            false
        | Proj (record, _, _)
        | Sort (Universe record | Proposition record | Strict record) ->
            ignore (visit bound level rigid record);
            false
        | Def _ | Con _ | Lit _ | Sort _ -> false
      and domain_uses bound level rigid binder domain =
        ignore
          (binder_uses
             (fun t ->
               ignore (visit bound level rigid t);
               false)
             binder);
        ignore (visit bound level rigid domain)
      in
      let rec scan level = function
        | Pi (binder, domain, body) ->
            domain_uses level level true binder domain;
            scan (level + 1) body
        | result -> ignore (visit level level true result)
      in
      scan 1 body;
      Some { suffix = body; position = 0; occurrences }
  with Limit -> None

let telescope_uses type_ arguments =
  match (arguments, type_) with
  | ( _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _,
      VPi (_, _, { body = Pi _ as body; _ }) ) ->
      index_telescope body
  | _ -> None

(* Hidden arguments can skip slots. Reduction can also expose an unrelated
   telescope. Trust only an identical suffix, and only advance the cursor. *)
let indexed_occurrence uses body =
  match uses with
  | None -> Unindexed
  | Some uses ->
      let rec seek () =
        if uses.suffix == body then uses.occurrences.(uses.position)
        else
          match uses.suffix with
          | Pi (_, _, next) ->
              uses.suffix <- next;
              uses.position <- uses.position + 1;
              seek ()
          | _ -> Unindexed
      in
      seek ()

let uses_argument uses body =
  match indexed_occurrence uses body with
  | Absent -> false
  | Under_meta | Rigid_use -> true
  | Unindexed -> free_in 0 body

(* Whether the variable occurs outside the arguments of metavariables. An
   occurrence among those arguments may be gone once the metavariable is
   solved; one outside them stays. *)
let rec free_rigidly index = function
  | Var other -> index = other
  | Def _ | Con _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> free_rigidly (index + 1) body
  | Pi (binder, domain, body) ->
      binder_uses (free_rigidly index) binder
      || free_rigidly index domain
      || free_rigidly (index + 1) body
  | App _ as application ->
      (not (applies_metavariable application)) && rigid_spine index application
  | Proj (record, _, _) -> free_rigidly index record
  | Sort (Universe level | Proposition level | Strict level) ->
      free_rigidly index level
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      false

(* Once the head is rigid, every prefix has the same head. *)
and rigid_spine index = function
  | App (fn, arg) -> rigid_spine index fn || free_rigidly index arg
  | head -> free_rigidly index head

and applies_metavariable = function
  | Meta _ -> true
  | App (fn, _) -> applies_metavariable fn
  | _ -> false

(* Structural equality of terms up to the names of binders. *)
let rec equal_terms left right =
  match (left, right) with
  | Var left, Var right
  | Def left, Def right
  | Con left, Con right
  | Meta left, Meta right ->
      left = right
  | Lit left, Lit right -> equal_literals left right
  | Lam (left_binder, left), Lam (right_binder, right) ->
      left_binder.visibility = right_binder.visibility && equal_terms left right
  | Pi (left_binder, left_domain, left), Pi (right_binder, right_domain, right)
    ->
      left_binder.visibility = right_binder.visibility
      && left_binder.irrelevant = right_binder.irrelevant
      && left_binder.erased = right_binder.erased
      && left_binder.flat = right_binder.flat
      && equal_terms left_domain right_domain
      && equal_terms left right
  | App (left_fn, left), App (right_fn, right) ->
      equal_terms left_fn right_fn && equal_terms left right
  | Proj (left, left_field, _), Proj (right, right_field, _) ->
      left_field = right_field && equal_terms left right
  | Sort (Universe left), Sort (Universe right)
  | Sort (Proposition left), Sort (Proposition right)
  | Sort (Strict left), Sort (Strict right) ->
      equal_terms left right
  | Sort (Omega left), Sort (Omega right)
  | Sort (Strict_omega left), Sort (Strict_omega right)
  | Sort (Proposition_omega left), Sort (Proposition_omega right) ->
      left = right
  | Sort Interval_universe, Sort Interval_universe
  | Sort Level_universe, Sort Level_universe ->
      true
  | Sort Size_universe, Sort Size_universe -> true
  | _ -> false

let rec spine_view arguments = function
  | App (fn, argument) -> spine_view (argument :: arguments) fn
  | head -> (head, arguments)

let short_name name =
  match String.rindex_opt name '.' with
  | Some index when index + 1 < String.length name ->
      String.sub name (index + 1) (String.length name - index - 1)
  | _ -> name
