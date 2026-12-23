module LevelTrials = Metas_level_trials

(* The equation [?m Γ x ⊔ i ⊔ … = ?n Γ] of a nested section. *)
type section = {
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
let commit section level first_witness second_witness =
  let { core; equation; inner; inner_level; outer; outer_level; rigid; _ } =
    section
  in
  LevelTrials.commit core equation
    [
      (inner, inner_level, level); (outer, outer_level, Term.VLevel (0, rigid));
    ]
    ~check:(fun () ->
      LevelTrials.verify core first_witness;
      LevelTrials.verify core second_witness)

(* Transport under a joined universe may leave m Γ x ⊔ i ⊔ j = n Γ.
   Require two independent record endpoints to give the same exact
   level for m. A bound or a permutation of the join is insufficient. *)
let solve_from_records section =
  let { core; equation; inner; inner_spine; outer_spine; rigid; _ } = section in
  let read left right =
    match left with
    | Term.VFlex (head, Term.EApp endpoint :: rest)
      when head = inner && LevelTrials.same_variables core outer_spine rest -> (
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
            slot = other && commit section level earlier q)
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
          commit section level inner_witness outer_witness)

(* A nested section can leave [m Γ x ⊔ i ⊔ ... = n Γ]. After applying
   the section to a function, separate equations can give both the
   precise level of [m] and the entire join for [n]. Infer only a
   rigid level shared by the original context and those applications.
   Recheck all three equations before keeping either assignment. *)
let solve core first (eq : Term.postponed) =
  let available = LevelTrials.available core first in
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
                 && LevelTrials.same_variables core outer_spine tail ->
              collect rigid (Some (inner, level, spine)) rest
          | _ -> false
        in
        collect [] None atoms
    | _ -> false
  in
  (not eq.guarded) && eq.level <= 32
  && (attempt eq.left eq.right || attempt eq.right eq.left)
