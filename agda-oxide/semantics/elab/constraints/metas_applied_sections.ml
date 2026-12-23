module LevelTrials = Metas_level_trials

(* [spine] lists the variables below [level], the latest first. *)
let rec applies_context core level = function
  | [] -> level = 0
  | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: rest
    when slot >= 0 && slot + 1 = level ->
      Term.tick core;
      applies_context core slot rest
  | _ -> false

(* The equation [m Γ x ⊔ a = n Γ] under a section's binder x. *)
type section = {
  core : Term.t;
  first : int;  (** The first metavariable that may be solved. *)
  equation : Term.postponed;
  inner : int;  (** m *)
  inner_value : Term.value;  (** [m Γ x] *)
  outer : int;  (** n *)
  outer_value : Term.value;  (** [n Γ] *)
  slot : int;  (** The level of the variable a. *)
  level : Term.value;  (** The variable a. *)
}

let section_of core first (equation : Term.postponed) join single =
  let available = LevelTrials.available core first in
  match (join, single) with
  | ( Term.VLevel
        ( 0,
          ( [
              ((Term.VFlex (inner, xs) as inner_value), 0);
              ((Term.VRigid (slot, []) as level), 0);
            ]
          | [
              ((Term.VRigid (slot, []) as level), 0);
              ((Term.VFlex (inner, xs) as inner_value), 0);
            ] ) ),
      (Term.VFlex (outer, ys) as outer_value) )
    when outer < inner && available inner && available outer
         && equation.level <= 32 && slot >= 0
         && slot + 1 < equation.level
         && applies_context core equation.level xs
         && applies_context core (equation.level - 1) ys ->
      Some
        {
          core;
          first;
          equation;
          inner;
          inner_value;
          outer;
          outer_value;
          slot;
          level;
        }
  | _ -> None

(* An enclosing application may have solved an earlier level
   with either the rigid level or the section at an endpoint.
   Only open an alias applied to this exact outer context. *)
let expose { core; first; equation; _ } = function
  | Term.VFlex (alias, spine) as value
    when Term.meta_birth core alias >= first
         && Term.meta_solved core alias
         && applies_context core (equation.level - 1) spine ->
      Eval.force core value
  | value -> value

(* [left] applies the section to a record, and [right] is its level a. *)
let is_endpoint { core; equation; inner; slot; _ } left right =
  let is_record argument =
    match Eval.force core (Eval.force_operand core argument) with
    | Term.VCon (constructor, _ :: _) ->
        Term.eta_record core (Term.constructor_info core constructor).datatype
    | _ -> false
  in
  match left with
  | Term.VFlex (id, Term.EApp argument :: rest)
    when id = inner && applies_context core (equation.level - 1) rest -> (
      match right with
      | Term.VRigid (level, []) -> level = slot && is_record argument
      | _ -> false)
  | _ -> false

let relates_endpoint section left right =
  is_endpoint section left right || is_endpoint section right left

(* Solve both levels by a, and keep them only if the witnesses that [check]
   verifies agree. *)
let commit section ~check =
  let { inner; inner_value; outer; outer_value; level; _ } = section in
  LevelTrials.commit section.core section.equation
    [ (inner, inner_value, level); (outer, outer_value, level) ]
    ~check

(* [copied] is a metavariable that [witness] must solve. *)
let commit_witnesses ?copied section ~prior (witness : Term.postponed) others =
  let core = section.core in
  commit section ~check:(fun () ->
      LevelTrials.verify core prior;
      Option.iter
        (fun copied ->
          Unify.resume core witness (fun () ->
              Unify.equate core witness.level witness.left witness.right);
          if not (Term.meta_solved core copied) then raise Term.Mismatch)
        copied;
      LevelTrials.verify core witness;
      List.iter (LevelTrials.verify core) others)

(* An applied section can have just one record argument.
   At the end of a declaration, try the constant family only
   if every remaining comparison besides the join fixes that
   level at this application, outside the section binder.
   Repeated equations at one origin supply one witness. *)
let solve_applied section ~(prior : Term.postponed) =
  let { core; equation; inner; outer; _ } = section in
  (* A solved zero can leave an earlier copy of the same
     comparison in the form [0 ⊔ m Γ record = a]. Only
     expose a binary join after finding a direct witness. *)
  let reduced = function
    | Term.VLevel (0, [ (_, 0); (_, 0) ]) as value -> Eval.force core value
    | value -> expose section value
  in
  let fixes_level (other : Term.postponed) =
    other == equation
    ||
    (Term.tick core;
     other.level + 1 = equation.level
     && other.origin = prior.origin
     && (not other.guarded)
     && Unify.resume core other (fun () ->
            let left = reduced other.left and right = reduced other.right in
            relates_endpoint section left right))
  in
  let pending = core.postponed in
  core.call_inference = Term.Unique
  && (not (core.metas.(inner).kept || core.metas.(outer).kept))
  && List.for_all fixes_level pending
  && commit section ~check:(fun () ->
         List.iter
           (fun other ->
             if other != equation then LevelTrials.verify core other)
           pending)

(* A dependent pair can compare the same join twice at the
   second endpoint: j = a and j = m Γ record. A bound alone
   does not determine the section. Compare the joins before
   solving, then replay both equations in the same trial. *)
let solve_joined section ~(prior : Term.postponed) =
  let { core; equation; slot; level; _ } = section in
  let has_endpoint accept = function
    | Term.VLevel (0, [ (x, 0); (y, 0) ]) ->
        (is_endpoint section x y && accept x)
        || (is_endpoint section y x && accept y)
    | _ -> false
  in
  let rec find budget accept = function
    | [] -> None
    | _ when budget = 0 -> None
    | (other : Term.postponed) :: rest ->
        Term.tick core;
        if
          (not other.guarded)
          && other.level = equation.level
          && other.origin <> prior.origin
          && accept other
        then Some other
        else find (budget - 1) accept rest
  in
  let equals_level (join : Term.postponed) =
    match join.right with
    | Term.VRigid (i, []) -> i = slot && has_endpoint (fun _ -> true) join.left
    | _ -> false
  in
  match find 128 equals_level core.postponed with
  | None -> false
  | Some join -> (
      let equals_section (other : Term.postponed) =
        other.origin = join.origin
        && is_endpoint section other.right level
        && Unify.resume core other (fun () ->
               has_endpoint
                 (Unify.convertible core other.level other.right)
                 other.left
               && Unify.convertible core join.level join.left other.left)
      in
      match find 128 equals_section core.postponed with
      | None -> false
      | Some other -> commit_witnesses section ~prior join [ other ])

(* A transport can also compare the section at a variable
   already in its context to a hole from the result signature.
   The record endpoint fixes the level. Require the signature
   to have both the variable and the level in scope, then
   solve and recheck the comparison in the same trial. *)
let solve_copied section ~(prior : Term.postponed) =
  let { core; equation; inner; outer; slot; _ } = section in
  let limit = equation.level - 1 in
  let rec distinct_slots seen = function
    | [] -> Some seen
    | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
      when i >= 0 && i < limit && not (List.mem i seen) ->
        Term.tick core;
        distinct_slots (i :: seen) rest
    | _ -> None
  in
  let available id =
    id < outer
    && id >= core.scope.completed_metas
    && not
         (Term.meta_solved core id || Term.meta_frozen core id
        || core.metas.(id).kept)
  in
  let copied_level left right =
    match (left, right) with
    | Term.VFlex (id, Term.EApp argument :: rest), Term.VFlex (copied, args)
      when id = inner && available copied && applies_context core limit rest
      -> (
        match Eval.force core (Eval.force_operand core argument) with
        | Term.VRigid (x, []) when x >= 0 && x < limit && x <> slot -> (
            match distinct_slots [] args with
            | Some seen when List.mem x seen && List.mem slot seen ->
                Some copied
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec find budget = function
    | [] -> false
    | _ when budget = 0 -> false
    | (other : Term.postponed) :: rest -> (
        Term.tick core;
        let copied =
          if
            other.guarded
            || other.level + 1 <> equation.level
            || other.origin = prior.origin
          then None
          else
            match copied_level other.left other.right with
            | None -> copied_level other.right other.left
            | found -> found
        in
        match copied with
        | Some copied -> commit_witnesses ~copied section ~prior other []
        | None -> find (budget - 1) rest)
  in
  find 128 core.postponed

(* A section can infer [m Γ x ⊔ a = n Γ] before its application.
   A transport needs two independent endpoints. With settled module
   parameters, allow only a direct application in unique inference. *)
let solve_section ~transport section =
  let { core; equation; _ } = section in
  let is_witness (other : Term.postponed) =
    (not other.guarded)
    && other.level + 1 >= equation.level
    &&
    let left = expose section other.left
    and right = expose section other.right in
    relates_endpoint section left right
  in
  let rec search budget prior = function
    | [] -> (
        match prior with
        | None -> false
        | Some prior ->
            transport
            && (core.call_inference = Term.Unique
                && solve_joined section ~prior
               || solve_copied section ~prior)
            || solve_applied section ~prior)
    | _ when budget = 0 -> false
    | (other : Term.postponed) :: rest -> (
        Term.tick core;
        match prior with
        | None ->
            let prior = if is_witness other then Some other else None in
            search (budget - 1) prior rest
        | Some first when first.Term.origin <> other.origin && is_witness other
          ->
            transport && commit_witnesses section ~prior:first other []
        | Some _ -> search (budget - 1) prior rest)
  in
  search 128 None core.postponed

let solve ~complete core first (eq : Term.postponed) =
  let transport = complete || core.Term.call_inference = Term.Lossy in
  let attempt join single =
    match section_of core first eq join single with
    | None -> false
    | Some section -> solve_section ~transport section
  in
  (not eq.guarded) && (attempt eq.left eq.right || attempt eq.right eq.left)
