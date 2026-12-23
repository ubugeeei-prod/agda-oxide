let same_variables = Metas_section_levels.same_variables

(* The body of an inferred family can live in Set (i ⊔ j ⊔ m) when
   its result must live in Set m. An earlier equation may already bound
   the same maximum by i ⊔ j. Only combine that equation with evidence
   from checking a solution. Keep ordinary level comparisons unchanged. *)
let infer core level inferred expected =
  let split = function
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ]) -> (
        match (a, b, c) with
        | (Term.VFlex _ as m), Term.VRigid (x, []), Term.VRigid (y, [])
        | Term.VRigid (x, []), (Term.VFlex _ as m), Term.VRigid (y, [])
        | Term.VRigid (x, []), Term.VRigid (y, []), (Term.VFlex _ as m) ->
            Some (m, x, y)
        | _ -> None)
    | _ -> None
  in
  match (split (Eval.force core inferred), Eval.force core expected) with
  | Some (m, x, y), (Term.VFlex (id, args) as target) when x <> y ->
      let rec slots limit a b = function
        | [] -> a && b
        | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
          when i >= 0 && i < limit ->
            Term.tick core;
            slots i (a || x = i) (b || y = i) rest
        | _ -> false
      in
      let same = function
        | Term.VFlex (n, spine) when id = n -> same_variables core args spine
        | _ -> false
      in
      let pair a b = (a = x && b = y) || (a = y && b = x) in
      let upper total = function
        | Term.VLevel (0, [ (Term.VRigid (a, []), 0); (Term.VRigid (b, []), 0) ])
          when pair a b -> (
            match split total with
            | Some (n, i, j) -> pair i j && same n
            | _ -> false)
        | _ -> false
      in
      let rec search fuel = function
        | [] -> false
        | _ when fuel = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            ((not q.guarded) && (upper q.left q.right || upper q.right q.left))
            || search (fuel - 1) rest
      in
      if slots level false false args && same m && search 32 core.postponed then
        ignore
          (Unify.try_equate core level target
             (Term.VLevel
                (0, [ (Term.VRigid (x, []), 0); (Term.VRigid (y, []), 0) ])))
  | _ -> ()

(* Whether the metavariable is open and at least as recent as [first]. *)
let available core first id =
  Term.meta_birth core id >= first
  && not (Term.meta_solved core id || Term.meta_frozen core id)

let verify core (equation : Term.postponed) =
  Unify.resume core equation (fun () ->
      if
        not (Unify.convertible core equation.level equation.left equation.right)
      then raise Term.Mismatch)

(* The equation [?m Γ x ⊔ i ⊔ … = ?n Γ] of a nested section. *)
type nested_section = {
  core : Term.t;
  equation : Term.postponed;
  inner : int;  (** [?m] *)
  inner_level : Term.value;  (** [?m Γ x] *)
  inner_spine : Term.elim list;
  outer : int;  (** [?n] *)
  outer_level : Term.value;  (** [?n Γ] *)
  outer_spine : Term.elim list;
  rigid : (Term.value * int) list;  (** The variables [i …] of the join. *)
}

let is_rigid_level { rigid; _ } slot =
  List.exists (function Term.VRigid (i, []), 0 -> slot = i | _ -> false) rigid

(* Whether [spine] has variables below [limit] in decreasing order. *)
let rec is_variable_spine core limit = function
  | [] -> true
  | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: rest
    when slot >= 0 && slot < limit ->
      Term.tick core;
      is_variable_spine core slot rest
  | _ -> false

(* The variable for which [actual] puts a function into the section
   [pattern], or -1. The variables after it move down by one. *)
let substituted_slot core pattern actual =
  let rec visit slot pattern actual =
    Term.tick core;
    match (pattern, actual) with
    | [], [] -> slot
    | ( Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: xs,
        Term.EApp y :: ys ) -> (
        match Eval.force core (Eval.force_operand core y) with
        | Term.VRigid (z, []) when x = if slot >= 0 then z else z + 1 ->
            visit slot xs ys
        | Term.VLam _ when slot < 0 -> visit x xs ys
        | _ -> -1)
    | _ -> -1
  in
  visit (-1) pattern actual

(* Read an equation from either side. *)
let either_side core (q : Term.postponed) read =
  Unify.resume core q (fun () ->
      match read q.left q.right with
      | Some _ as found -> found
      | None -> read q.right q.left)

(* An equation at [level] that applies the section [meta spine] to a function
   and equates it with a value that [accept] takes. *)
let find_application core level meta spine accept =
  let read left right =
    match Eval.force core left with
    | Term.VFlex (head, actual) when head = meta ->
        let slot = substituted_slot core spine actual in
        if slot < 0 then None
        else
          let value = Eval.force core right in
          if accept slot value then Some (slot, value) else None
    | _ -> None
  in
  let rec search fuel = function
    | [] -> None
    | _ when fuel = 0 -> None
    | (q : Term.postponed) :: rest -> (
        Term.tick core;
        let result =
          if q.guarded || q.level <> level then None
          else either_side core q read
        in
        match result with
        | Some (slot, value) -> Some (q, slot, value)
        | None -> search (fuel - 1) rest)
  in
  search 64 core.Term.postponed

(* Solve [?m Γ x] as [level] and [?n Γ] as the join of the variables, if the
   equation and both witnesses then hold. *)
let commit_nested section level first_witness second_witness =
  let { core; equation; inner; inner_level; outer; outer_level; rigid; _ } =
    section
  in
  Unify.trial ~commit:true core (fun () ->
      Unify.resume core equation (fun () ->
          Unify.equate core equation.level inner_level level;
          Unify.equate core equation.level outer_level (Term.VLevel (0, rigid)));
      if not (Term.meta_solved core inner && Term.meta_solved core outer) then
        raise Term.Mismatch;
      verify core first_witness;
      verify core second_witness;
      verify core equation)
  = Unify.Fits

(* Transport under a joined universe may leave m Γ x ⊔ i ⊔ j = n Γ.
   Require two independent record endpoints to give the same exact
   level for m. A bound or a permutation of the join is insufficient. *)
let solve_from_records section =
  let { core; equation; inner; inner_spine; outer_spine; rigid; _ } = section in
  let read left right =
    match left with
    | Term.VFlex (head, Term.EApp endpoint :: rest)
      when head = inner && same_variables core outer_spine rest -> (
        match Eval.force core right with
        | Term.VRigid (slot, []) as level when is_rigid_level section slot -> (
            match Eval.force core (Eval.force_operand core endpoint) with
            | Term.VCon (id, _ :: _)
              when Term.eta_record core (Term.constructor_info core id).datatype
              ->
                Some (slot, level)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec search fuel prior = function
    | [] -> false
    | _ when fuel = 0 -> false
    | (q : Term.postponed) :: rest -> (
        Term.tick core;
        let is_independent =
          (not q.guarded)
          && q.level >= equation.level - 1
          && q.level <= equation.level
          &&
          match prior with
          | Some ((earlier : Term.postponed), _) -> earlier.origin <> q.origin
          | None -> true
        in
        let hit = if is_independent then either_side core q read else None in
        match (hit, prior) with
        | None, _ -> search (fuel - 1) prior rest
        | Some (slot, _), None -> search (fuel - 1) (Some (q, slot)) rest
        | Some (slot, level), Some (earlier, other) ->
            slot = other && commit_nested section level earlier q)
  in
  match (inner_spine, rigid) with
  | ( Term.EApp { operand_raw = Term.VRigid (slot, []) } :: _,
      [ (Term.VRigid (i, []), 0); (Term.VRigid (j, []), 0) ] )
    when slot = equation.level - 1
         && i <> j && i >= 0 && i < slot && j >= 0 && j < slot ->
      search 128 None core.postponed
  | _ -> false

(* The section applied to a function gives the level of [?m], and the outer
   one applied to the same function gives the whole join. *)
let solve_from_applications section =
  let { core; equation; inner; inner_spine; outer; outer_spine; rigid; _ } =
    section
  in
  let is_shared slot = function
    | Term.VRigid (level, []) ->
        List.for_all
          (function Term.VRigid (i, []), 0 -> i >= 0 && i < slot | _ -> false)
          rigid
        && is_rigid_level section level
    | _ -> false
  in
  match
    find_application core (equation.level - 1) inner inner_spine is_shared
  with
  | None -> false
  | Some (inner_witness, slot, level) -> (
      let is_join other value =
        other = slot
        && Unify.convertible core (equation.level - 2)
             (Term.VLevel (0, rigid))
             value
      in
      match
        find_application core (equation.level - 2) outer outer_spine is_join
      with
      | None -> false
      | Some (outer_witness, _, _) ->
          commit_nested section level inner_witness outer_witness)

(* A nested section can leave [m Γ x ⊔ i ⊔ ... = n Γ]. After applying
   the section to a function, separate equations can give both the
   precise level of [m] and the entire join for [n]. Infer only a
   rigid level shared by the original context and those applications.
   Recheck all three equations before keeping either assignment. *)
let try_nested_section core first (eq : Term.postponed) =
  let available = available core first in
  let attempt join single =
    match (join, single) with
    | ( Term.VLevel (0, (([ _; _; _ ] | [ _; _; _; _ ]) as atoms)),
        (Term.VFlex (outer, outer_spine) as outer_level) )
      when available outer && is_variable_spine core eq.level outer_spine ->
        let rec collect rigid hole = function
          | [] -> (
              match hole with
              | Some (inner, inner_level, inner_spine) ->
                  let section =
                    {
                      core;
                      equation = eq;
                      inner;
                      inner_level;
                      inner_spine;
                      outer;
                      outer_level;
                      outer_spine;
                      rigid;
                    }
                  in
                  core.call_inference = Term.Unique
                  && solve_from_applications section
                  || solve_from_records section
              | None -> false)
          | ((Term.VRigid (_, []), 0) as variable) :: rest ->
              collect (variable :: rigid) hole rest
          | ((Term.VFlex (inner, (Term.EApp _ :: tail as spine)) as level), 0)
            :: rest
            when hole = None && outer < inner && available inner
                 && is_variable_spine core eq.level spine
                 && same_variables core outer_spine tail ->
              collect rigid (Some (inner, level, spine)) rest
          | _ -> false
        in
        collect [] None atoms
    | _ -> false
  in
  (not eq.guarded) && eq.level <= 32
  && (attempt eq.left eq.right || attempt eq.right eq.left)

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
  let available = available core first in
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

(* Solve both levels by a, and keep them only if [witnesses] agree. *)
let commit section (witnesses @ local) =
  let { core; equation; inner; outer; level; _ } = section in
  Unify.trial ~commit:true core (fun () ->
      Unify.resume core equation (fun () ->
          Unify.equate core equation.level section.inner_value level;
          Unify.equate core equation.level section.outer_value level);
      if not (Term.meta_solved core inner && Term.meta_solved core outer) then
        raise Term.Mismatch;
      witnesses ();
      verify core equation)
  = Unify.Fits

(* [copied] is a metavariable that [witness] must solve. *)
let commit_witnesses ?copied section ~prior (witness : Term.postponed) others =
  let core = section.core in
  commit section (fun () ->
      verify core prior;
      Option.iter
        (fun copied ->
          Unify.resume core witness (fun () ->
              Unify.equate core witness.level witness.left witness.right);
          if not (Term.meta_solved core copied) then raise Term.Mismatch)
        copied;
      verify core witness;
      List.iter (verify core) others)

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
  && commit section (fun () ->
         List.iter
           (fun other -> if other != equation then verify core other)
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

let try_section ~complete core first (eq : Term.postponed) =
  let transport = complete || core.Term.call_inference = Term.Lossy in
  let attempt join single =
    match section_of core first eq join single with
    | None -> false
    | Some section -> solve_section ~transport section
  in
  (not eq.guarded) && (attempt eq.left eq.right || attempt eq.right eq.left)

(* Once a declaration can learn nothing more from its arguments,
   lossy inference may try matching the operands of two small joins.
   A join is not injective. Keep only a fresh assignment that makes the
   entire equation convertible and leave every constraint for retry. *)
let try_argument st mark also (q : Term.postponed) =
  let rec align slot xs ys =
    match (xs, ys) with
    | [], [] -> slot
    | (Term.VRigid (i, []), 0) :: xs, (Term.VRigid (j, []), 0) :: ys when i = j
      ->
        align slot xs ys
    | ( ((Term.VFlex (m, _) as hole), 0) :: xs,
        ((Term.VRigid (_, []) as rigid), 0) :: ys )
    | ( ((Term.VRigid (_, []) as rigid), 0) :: xs,
        ((Term.VFlex (m, _) as hole), 0) :: ys )
      when Option.is_none slot
           && (let birth = Term.meta_birth st m in
               birth >= mark
               || List.exists
                    (fun (first, limit) ->
                      Term.tick st;
                      first <= birth && birth < limit)
                    also)
           && not (Term.meta_frozen st m || Term.meta_solved st m) ->
        align (Some (m, hole, rigid)) xs ys
    | _ -> None
  in
  match (q.left, q.right) with
  | Term.VLevel (0, xs), Term.VLevel (0, ys)
    when st.call_inference = Term.Lossy
         && st.faces.path < 0 && q.arguments > 0 && (not q.guarded)
         && List.compare_length_with xs 3 <= 0 -> (
      match align None xs ys with
      | Some (m, hole, rigid) ->
          Unify.trial ~commit:true st (fun () ->
              Unify.resume st q (fun () ->
                  Unify.equate st q.level hole rigid;
                  if
                    not
                      (Term.meta_solved st m
                      && Unify.convertible st q.level q.left q.right)
                  then raise Term.Mismatch))
          = Unify.Fits
      | None -> false)
  | _ -> false

let sealed_arguments st mark =
  let rec search fuel = function
    | [] -> ()
    | _ when fuel = 0 -> ()
    | q :: rest ->
        Term.tick st;
        ignore (try_argument st mark [] q);
        search (fuel - 1) rest
  in
  if
    st.Term.postponed <> []
    && st.call_inference = Term.Lossy
    && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then search 64 st.postponed

let try_sections ~also ~complete core first eq =
  (complete
  || core.Term.call_inference = Term.Lossy
  || core.call_inference = Term.Unique)
  && try_section ~complete core first eq
  || (core.call_inference = Term.Unique || core.call_inference = Term.Lossy)
     && try_nested_section core first eq
  || try_argument core first also eq
  || Metas_section_levels.solve ~early:false core first eq
