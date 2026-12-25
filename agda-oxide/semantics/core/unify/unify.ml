include Unify_rigid_support
include Unify_metavariables
include Unify_variance
include Unify_clause_heads
include Unify_trials
include Unify_spines
include Unify_projected_systems
include Unify_injectivity
include Unify_faces
include Unify_interval
include Unify_path_lines
include Unify_paths
include Unify_level_order
module Arguments = Unify_arguments
module Bodies = Unify_bodies
module ClauseHeads = Unify_clause_heads
module ClauseResults = Unify_clause_results
module Conversion = Unify_conversion
module Faces = Unify_faces
module FamilyParameters = Unify_family_parameters
module Flexible = Unify_flexible
module Inference = Unify_inference
module Injectivity = Unify_injectivity
module Interval = Unify_interval
module LevelOrder = Unify_level_order
module Metavariables = Unify_metavariables
module Neighbors = Unify_neighbors
module PathLines = Unify_path_lines
module Paths = Unify_paths
module ProjectedCalls = Unify_projected_calls
module ProjectedSystems = Unify_projected_systems
module RigidPatterns = Unify_rigid_patterns
module RigidSupport = Unify_rigid_support
module Solutions = Unify_solutions
module Sorts = Unify_sorts
module Spines = Unify_spines
module Split = Unify_split
module Transport = Unify_transport
module Trials = Unify_trials
module Variance = Unify_variance
module Weakening = Unify_weakening

(* The shared conversion operations retain no term state. *)
let rec engine : Spines.engine @ portable =
  {
    unify;
    same;
    postpone;
    unify_spine;
    same_spine;
    unify_stuck_spines;
    unify_call_spines;
    compare_partial_spine;
    unify_argument;
    unify_values;
  }

and same st level left right =
  let depth = st.Term.depth in
  try
    unify st Read level left right;
    true
  with Term.Mismatch ->
    st.depth <- depth;
    false

and postpone st (mode @ local) level left right =
  if can_solve mode then
    st.Term.postponed <-
      {
        Term.level;
        Term.left;
        Term.right;
        Term.origin = st.Term.origin;
        Term.inversion = st.inversion_depth;
        Term.arguments = Trials.observed_arguments st;
        Term.guarded = false;
      }
      :: st.postponed
  else raise Term.Mismatch

and same_field_transport st level left right =
  Spines.same_field_transport engine st level left right

and unify st (mode @ local) level left right =
  Transport.compare_calls st mode level left right (fun () ->
      Conversion.unify engine st mode level left right)
  [@nontail]

and lossy_compare st level left right =
  Injectivity.lossy_compare engine st level left right

and unify_lambdas st (mode @ local) level a left b right =
  Spines.unify_lambdas engine st mode level a left b right

and unify_transport st (mode @ local) level projections left right =
  Transport.compare engine st mode level projections left right

and unify_on_faces st (mode @ local) level id spine other =
  ProjectedSystems.unify_on_faces engine st mode level id spine other

and same_split_images st (mode @ local) level fn left right =
  ProjectedSystems.same_split_images engine st mode level fn left right

and compare_split_comp st (mode @ local) level fn prefix arg comp transport
    result =
  ProjectedSystems.compare_split_comp engine st mode level fn prefix arg comp
    transport result

and unify_composition st (mode @ local) level names left right =
  ProjectedSystems.unify_composition engine st mode level names left right

and unify_composition_system st (mode @ local) level names face sides sides'
    base other =
  ProjectedSystems.unify_composition_system engine st mode level names face
    sides sides' base other

and unify_glue st (mode @ local) level names left right =
  ProjectedSystems.unify_glue engine st mode level names left right

and glue_eta st (mode @ local) level id spine other =
  ProjectedSystems.glue_eta engine st mode level id spine other

and compare_glue_transport st (mode @ local) level names transport composition
    family psi base prefix side image =
  ProjectedSystems.compare_glue_transport engine st mode level names transport
    composition family psi base prefix side image

and assign_blocked_path st level blocked blocker original forced =
  PathLines.assign_blocked_path ~unify st level blocked blocker original forced

and assign_path ?pending st level blocked rhs =
  PathLines.assign_path ~unify ?pending st level blocked rhs

and recover_function_line st level pending left right =
  Paths.recover_function_line ~unify st level pending left right

and unify_path st (mode @ local) level left left_spine right right_spine =
  Paths.unify_path ~unify st mode level left left_spine right right_spine

and unify_constructor_function st (mode @ local) level id spine constructor =
  Paths.unify_constructor_function engine st mode level id spine constructor

and unify_partial_functions st (mode @ local) level left left_spine right
    right_spine =
  Injectivity.unify_partial_functions engine st mode level left left_spine right
    right_spine

and invert_successor_sum st level id spine result =
  Injectivity.invert_successor_sum engine st level id spine result

and use_injectivity st level id spine blocker other =
  Injectivity.use_injectivity engine st level id spine blocker other

and invert_clause st level id spine blocker arguments clause other =
  Injectivity.invert_clause engine st level id spine blocker arguments clause
    other

and unify_eta st (mode @ local) level constructor fields other constructor_left
    =
  Spines.unify_eta engine st mode level constructor fields other
    constructor_left

and unify_interval st (mode @ local) level left right =
  Interval.unify_interval engine st mode level left right

and interval_below st level left right =
  Interval.interval_below engine st level left right

and general_below st level left right =
  Interval.general_below engine st level left right

(* Nested partial applications share the outer inspection. A successful
   read with no mode-dependent decisions discharges only the immediately
   following walk, at the same depth and in the same solution state. *)
and compare_partial_spine st (mode @ local) level left right =
  match mode with
  | Read | Inspect _ -> check_spine st mode level left right
  | Solve ->
      let read = inspect st in
      if not (check_spine st read level left right) then false
      else (
        (match read with
        | Inspect { replay = false; _ } -> ()
        | _ -> unify_spine st Solve level left right);
        true)

and same_spine st level left right = check_spine st Read level left right

and check_spine st (mode @ local) level left right =
  let depth = st.Term.depth in
  try
    unify_spine st mode level left right;
    true
  with Term.Mismatch ->
    st.depth <- depth;
    false

and unify_values st (mode @ local) level left right =
  match (left, right) with
  | [], [] -> ()
  | left :: left_rest, right :: right_rest ->
      unify_values st mode level left_rest right_rest;
      let left = Eval.force_operand st left in
      let right = Eval.force_operand st right in
      if not (Neighbors.repeats_field st left right left_rest right_rest) then
        unify st mode level left right
  | _ -> raise Term.Mismatch

(* [compareElims] starts a new problem for each compared argument.
   Siblings share the parent depth. Nested inversion has its own limit. *)
and unify_argument st (mode @ local) level left right =
  let depth = st.Term.argument_depth in
  let module Calls = Unify_calls in
  let #(left, right) =
    match mode with
    | Solve -> Calls.record_arguments st left right
    | Read | Inspect _ -> #(left, right)
  in
  st.argument_depth <- depth + 1;
  match unify st mode level left right with
  | () -> st.argument_depth <- depth
  | exception error ->
      st.argument_depth <- depth;
      raise error

and unify_spine st (mode @ local) level left right =
  match (left, right) with
  | [], [] -> ()
  | Term.EApp left :: left_rest, Term.EApp right :: right_rest ->
      let left = Eval.force_operand st left in
      let right = Eval.force_operand st right in
      unify_spine st mode level left_rest right_rest;
      if not (Neighbors.repeats_argument st left right left_rest right_rest)
      then unify_argument st mode level left right
  | Term.EProj (left, _) :: left_rest, Term.EProj (right, _) :: right_rest ->
      if left <> right then raise Term.Mismatch;
      unify_spine st mode level left_rest right_rest
  | _ -> raise Term.Mismatch

(* Compare two stuck applications of the same function argument by
   argument, skipping the arguments it never uses. Upstream [compareElims]
   ignores such a [Nonvariant] argument, so [f n ?m = f n k] leaves [?m]
   open when no clause of [f] uses its second argument. An erased argument can
   still supply checked evidence for an irrelevant goal on the other side. *)
and unify_stuck_spines st (mode @ local) level id left right =
  let pending = st.Term.postponed in
  compare_stuck st mode level id left right false;
  if st.postponed != pending && mode = Solve && nonvariant_arguments st id = 0
  then Unify_singletons.retry engine st level id left right pending

and unify_call_spines st level id left right =
  compare_stuck st Solve level id left right
    (st.Term.call_inference = Term.Lossy)

and compare_stuck st (mode @ local) level id left right trial =
  if left != right && not (probe_spines st mode left right) then (
    let nonvariant = nonvariant_arguments st id in
    if nonvariant = 0 && not trial then unify_spine st mode level left right
    else
      let before = st.postponed in
      let rec go left right =
        match (left, right) with
        | [], [] -> 0
        | Term.EApp left :: left_rest, Term.EApp right :: right_rest ->
            let left = Eval.force_operand st left in
            let right = Eval.force_operand st right in
            let position = go left_rest right_rest in
            (* A call trial with an unrecoverable delay must roll back.
               Avoid speculative work on the remaining arguments. *)
            if trial && Trials.unrecoverable st level before then
              raise Term.Mismatch;
            (if
               position >= max_polarity_arguments
               || nonvariant land (1 lsl position) = 0
             then
               if trial then
                 Transport.trial_argument engine st level id position before
                   left right
               else unify_argument st mode level left right
             else
               match (left, right) with
               | Term.VDef (left, left_spine), Term.VDef (right, right_spine)
                 when left = Term.erased && right = Term.erased ->
                   reuse_erased_evidence st mode level left_spine right_spine
               | _ -> ());
            position + 1
        | Term.EProj (left, _) :: left_rest, Term.EProj (right, _) :: right_rest
          ->
            if left <> right then raise Term.Mismatch;
            go left_rest right_rest + 1
        | _ -> raise Term.Mismatch
      in
      ignore (go left right);
      if trial && st.postponed != before then
        match st.postponed with
        | later :: first :: _ when Trials.paired_endpoints st level before ->
            st.postponed <- before;
            unify_argument st mode level first.left first.right;
            unify_argument st mode level later.left later.right
        | _ -> ())

and unify_sort st (mode @ local) level left right =
  Sorts.unify_sort engine st mode level left right

and level_equal st level left right =
  Sorts.level_equal engine st level left right

and unify_level st (mode @ local) level left right =
  Sorts.unify_level engine st mode level left right

and absorb_level_maximum st level left right =
  Sorts.absorb_level_maximum engine st level left right

and solve st level meta spine value left right =
  Metavariables.solve engine st level meta spine value left right

let same_call = Unify_calls.same_call
let convertible st level left right = same st level left right

let equate st level left right =
  let depth = st.Term.depth in
  try
    Eval.with_record_lines st (fun () ->
        Transport.with_call_checks st (fun () ->
            unify st Solve level left right))
  with Term.Mismatch ->
    st.depth <- depth;
    raise Term.Mismatch

let applied = Arguments.applied
let record_fields = Arguments.record_fields
let eta_unit_type = Arguments.eta_unit_type
let singleton_term = Arguments.singleton_term

(* [left = right] waits until [left] is no longer a metavariable, and is
   then checked as any postponed equation. *)
let postpone_guarded st level left right =
  st.Term.postponed <-
    {
      Term.level;
      Term.left;
      Term.right;
      Term.origin = st.Term.origin;
      Term.inversion = st.inversion_depth;
      Term.arguments = Trials.observed_arguments st;
      Term.guarded = true;
    }
    :: st.postponed

(* Run [retried] on a postponed equation at the inversion depth where it
   was postponed. *)
let resume st (equation : Term.postponed) (retried @ local) =
  let depth = st.Term.inversion_depth and arguments = st.argument_depth in
  st.argument_depth <- equation.Term.arguments;
  st.inversion_depth <- equation.inversion;
  match retried () with
  | result ->
      st.inversion_depth <- depth;
      st.argument_depth <- arguments;
      result
  | exception error ->
      st.inversion_depth <- depth;
      st.argument_depth <- arguments;
      raise error

let try_equate_mode ~commit st level left right =
  trial ~commit st (fun () -> unify st Solve level left right)

let try_equate st level left right =
  try_equate_mode ~commit:true st level left right = Fits

let probe_equate st level left right =
  try_equate_mode ~commit:false st level left right

let proposition = Arguments.proposition
let eta_record_type = Arguments.eta_record_type

include Arguments.Make (struct
  let same = same
  let equate = equate
  let try_equate = try_equate
  let postpone st level left right = postpone st Solve level left right
  let cancel_offsets = cancel_offsets
  let face_maps = face_maps
  let substitute_faces = substitute_faces
end)

(* Upstream retries a postponed equation at its type. The unifier does not
   record that type, but two applications of one global head, or two calls
   stuck on variables, have the head's type: when the untyped comparison
   fails, their arguments are compared at the head's domains, as
   [equate_argument] does. A variable head has no recorded type here. *)
let equate_retried st (equation : Term.postponed) =
  let level = equation.Term.level in
  match equate st level equation.left equation.right with
  | () -> ()
  | exception Term.Mismatch -> (
      let depth = st.Term.depth in
      try
        let left_value = Eval.force st equation.left
        and right_value = Eval.force st equation.right in
        match (left_value, right_value) with
        | Term.VDef (fn, args), Term.VRigid (_, Term.EProj _ :: _)
        | Term.VRigid (_, Term.EProj _ :: _), Term.VDef (fn, args)
          when fn >= 0 && st.faces.path >= 0
               && Paths.awaits_argument st fn
               && st.operand_capture = None
               && not (Eval.rewriting_active st) -> (
            (* A checked line supplies the type lost by record eta.
               Compare at a fresh point so singleton eta can apply. *)
            match Spines.applied_type st (Term.global st fn) args with
            | Term.VDef (id, [ _; _; Term.EApp family; _ ]) as path
              when id = st.faces.path
                   && eta_unit_type st (level + 1)
                        (Eval.apply st
                           (Eval.force_operand st family)
                           (Term.VRigid (level, []))) ->
                equate_argument st
                  ~variable_type:(fun _ -> raise Term.Mismatch)
                  level path left_value right_value
            | _ -> raise Term.Mismatch)
        | Term.VDef (head, left), Term.VDef (other, right)
        | Term.VBlocked (head, left, _), Term.VBlocked (other, right, _)
          when head = other
               &&
               match (left_value, right_value) with
               | Term.VBlocked (_, _, left), Term.VBlocked (_, _, right) ->
                   left = Term.rigid && right = Term.rigid
               | _ -> true ->
            ignore
              (equate_spine st
                 ~variable_type:(fun _ -> raise Term.Mismatch)
                 level (Term.global st head).Term.type_value left right)
        | _ -> raise Term.Mismatch
      with Term.Mismatch ->
        st.depth <- depth;
        raise Term.Mismatch)

(* An unsolved blocker keeps this PathP application stuck. Opposite a
   neutral application of the same primitive, only [assign_path] could
   make progress. It needs exactly six arguments, and every argument of
   the path meta must force to a bare variable. A projection on a rigid
   variable can never disappear. Limit the search for such a witness.
   Recheck the solution on every pass, including after a rollback. *)
let waits_on_path st (equation : Term.postponed) =
  let rec projected n = function
    | _ when n = 0 -> false
    | Term.EProj _ :: _
    | Term.EApp { Term.operand_raw = Term.VRigid (_, _ :: _) } :: _ ->
        true
    | Term.EApp _ :: rest -> projected (n - 1) rest
    | [] -> false
  in
  match (equation.Term.left, equation.right) with
  | Term.VBlocked (op, spine, m), Term.VDef (other, _)
  | Term.VDef (other, _), Term.VBlocked (op, spine, m)
    when op = other && op >= 0 && m >= 0
         && st.Term.metas.(m).Term.solution = None
         && path_application st op && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match Eval.observed_spine st spine with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ -> true
      | [
       Term.EApp { Term.operand_raw = Term.VRigid (_, []) };
       Term.EApp { Term.operand_raw = Term.VFlex (p, args) };
       _;
       _;
       _;
       _;
      ] ->
          p = m && projected 8 (Eval.observed_spine st args)
      | _ -> false)
  | _ -> false

(* Upstream's [solveAwakeConstraints], run where a trial has just solved
   metavariables: a postponed equation that is now definitely false makes
   the trial fail. [awake] selects the equations that the solved
   metavariables woke, as upstream wakes only those. A guarded equation sleeps until its
   metavariable is solved. What a retried equation solves is kept with the
   trial; an equation that still waits is left as it was. *)
let wake ?(awake = fun _ -> true) st =
  List.iter
    (fun (equation : Term.postponed) ->
      Term.tick st;
      if
        awake equation
        && not (waits_on_guard st equation || waits_on_path st equation)
      then
        match
          trial ~commit:true st (fun () ->
              resume st equation (fun () -> equate_retried st equation))
        with
        | Different -> raise Term.Mismatch
        | Waits when Faces.escaping_path_domain st equation ->
            raise Term.Mismatch
        | Fits | Waits -> ())
    (List.rev st.Term.postponed)

(* A solved blocker can expose the same expensive path equation under
   another argument. Retain only a successful comparison that never used
   the absolute argument depth. The ordinary eight-entry key below keeps
   its exact context requirements. *)
type completed_path = {
  equation : Term.postponed;
  epoch : int;
  mutable remaining : int;
}

let path_candidate st (eq : Term.postponed) =
  match (eq.left, eq.right) with
  | Term.VBlocked (i, _, m), Term.VDef (j, _)
  | Term.VDef (j, _), Term.VBlocked (i, _, m) ->
      i = j && i >= 0 && i < st.Term.global_count && m >= 0 && m < st.meta_count
      && Term.meta_solved st m && path_application st i
      && st.scope.opening_at < 0
      && st.call_inference = Term.Unique
      && st.operand_capture = None
      && not (Eval.rewriting_active st)
  | _ -> false

(* Bound both one search and the total graph work against any one
   entry. Give a saved result at most 1/32 of its admission cost. *)
let path_budget = 8192

(* Recheck both raw operands without using solutions. The temporary
   comparison owns any capture pairs it constructs. *)
let repeated_path st (eq : Term.postponed) paths =
  path_candidate st eq
  &&
  let start = st.fuel in
  let rec find = function
    | [] -> false
    | entry :: rest ->
        let budget = path_budget - (start - st.fuel) in
        let old = entry.equation in
        budget > 0
        && ((entry.remaining > 0
            && entry.epoch = st.retractions
            && old.level = eq.level && old.origin = eq.origin
            && old.inversion = eq.inversion
            &&
            let before = st.fuel in
            let limit = min budget entry.remaining in
            let matched =
              Eval.with_record_lines st (fun () ->
                  Spines.matching_equations st limit old.left old.right eq.left
                    eq.right)
            in
            entry.remaining <- entry.remaining - (before - st.fuel);
            matched)
           || find rest)
  in
  find paths

(* Retry postponed equations until none makes progress. A definite failure
   returns the offending equation; undecided ones stay postponed. *)
let retry st =
  let failed = ref None in
  let progress = ref true in
  (* Both tables belong to one pass. A zero cursor invalidates both.
     Every intervening comparison must leave the store and queue
     unchanged. The first table always requires identical operands and
     context. Only the path table can use the depth observation above. *)
  let capacity = 8 in
  let paths = ref [] in
  let rec seen (eq : Term.postponed) completed i =
    if i < 0 then false
    else
      let last : Term.postponed = completed.(i) in
      last.left == eq.left && last.right == eq.right && last.level = eq.level
      && last.origin = eq.origin
      && last.inversion = eq.inversion
      && last.arguments = eq.arguments
      || seen eq completed (i - 1)
  in
  let rec pass completed cursor = function
    | [] -> ()
    | (equation : Term.postponed) :: rest ->
        if cursor = 0 && !paths <> [] then paths := [];
        if waits_on_guard st equation then (
          st.postponed <- equation :: st.postponed;
          pass completed 0 rest)
        else if !failed <> None then pass completed 0 rest
        else if waits_on_path st equation then (
          Term.tick st;
          st.postponed <- equation :: st.postponed;
          pass completed 0 rest)
        else if
          cursor > 0 && (not equation.guarded)
          && (seen equation completed (min capacity cursor - 1)
             || (!paths <> [] && repeated_path st equation !paths))
        then (
          Term.tick st;
          pass completed cursor rest)
        else
          let origin = st.origin and fuel = st.fuel in
          let before = st.solved
          and count = st.meta_count
          and queue = st.postponed in
          let reads = st.scope.argument_reads and epoch = st.retractions in
          st.origin <- equation.origin;
          (try resume st equation (fun () -> equate_retried st equation)
           with Term.Mismatch -> failed := Some equation);
          st.origin <- origin;
          if
            before <> st.solved || count <> st.meta_count
            || queue != st.postponed || equation.guarded
            || st.operand_capture <> None || Eval.rewriting_active st
            || !failed <> None
          then pass completed 0 rest
          else if fuel - st.fuel < 4096 then pass completed cursor rest
          else
            let () =
              if
                fuel - st.fuel >= 32 * path_budget
                && epoch = st.retractions
                && reads = st.scope.argument_reads
                && path_candidate st equation
              then
                paths :=
                  { equation; epoch; remaining = path_budget }
                  :: List.take 15 !paths
            in
            let completed =
              if Array.length completed = 0 then Array.make capacity equation
              else completed
            in
            completed.(cursor mod capacity) <- equation;
            pass completed (cursor + 1) rest
  in
  while !progress && !failed = None && st.Term.postponed <> [] do
    let pending = List.rev st.postponed in
    let solved = st.solved in
    st.postponed <- [];
    Transport.with_reads st (fun () -> pass [||] 0 pending);
    progress :=
      st.solved <> solved || List.length st.postponed < List.length pending
  done;
  !failed

let uses_field = Inference.uses_field
let name_fields = Unify_pair_solutions.name_fields

let try_stuck_family ?projection st =
  Inference.try_stuck_family ~same ?projection st

let level_leq st level left right =
  LevelOrder.level_leq ~convertible st level left right

let constrain_level_leq st level left right =
  LevelOrder.constrain_level_leq ~convertible ~equate st level left right

let sort_leq st level left right =
  LevelOrder.sort_leq ~convertible st level left right

let constrain_sort_leq st level left right =
  LevelOrder.constrain_sort_leq ~convertible ~equate st level left right

let level_can_default st id = LevelOrder.level_can_default ~convertible st id

let solve_level_leq ~open_sort st level left right =
  LevelOrder.solve_level_leq ~try_equate ~open_sort st level left right

let solve_sort_leq ~open_sort st level left right =
  LevelOrder.solve_sort_leq ~try_equate ~open_sort st level left right
