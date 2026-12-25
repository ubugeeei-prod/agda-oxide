module ClauseHeads = Unify_clause_heads
module ClauseResults = Unify_clause_results
module Metavariables = Unify_metavariables
module Paths = Unify_paths
module Spines = Unify_spines
module Trials = Unify_trials
module Variance = Unify_variance

let invert_clause = Unify_clause_inversion.invert_clause

let cancel_offsets st left right =
  match (Eval.observed st left, Eval.observed st right) with
  | ( Term.VDef
        ( f,
          [
            Term.EApp { Term.operand_raw = Term.VRigid _ as x };
            Term.EApp
              {
                Term.operand_raw =
                  Term.VLit ((Term.Nat _ | Term.Wide_nat _) as a);
              };
          ] ),
      Term.VDef
        ( g,
          [
            Term.EApp { Term.operand_raw = Term.VRigid _ as y };
            Term.EApp
              {
                Term.operand_raw =
                  Term.VLit ((Term.Nat _ | Term.Wide_nat _) as b);
              };
          ] ) )
    when f = g && Eval.left_addition st f ->
      if not (Term.equal_literals a b) then raise Term.Mismatch;
      #(x, y)
  | _ -> #(left, right)

let literal_predecessor st number argument =
  if Term.natural_zero number then raise Term.Mismatch;
  match Eval.observed st argument with
  | Term.VDef
      ( id,
        [
          Term.EApp { Term.operand_raw = Term.VRigid _ };
          Term.EApp
            { Term.operand_raw = Term.VLit (Term.Nat _ | Term.Wide_nat _) };
        ] )
    when Eval.left_addition st id ->
      raise Term.Mismatch
  | _ -> Term.VLit (Term.natural_pred number)

(* Peel successors out of a known addition result when the second addend
   is stuck on a rigid head. Zero would return that neutral unchanged;
   only a successor can produce a constructor here. The final neutral
   must be the second addend or a sum with that same second addend. *)
let invert_successor_sum (engine : Spines.engine) st level id spine result =
  (not (Term.rewrite_uninvertible st id))
  &&
  match (result, spine) with
  | Term.VRigid (variable, []), [ Term.EApp right; Term.EApp unknown ] -> (
      let right = Eval.force_operand st right in
      let unknown = Eval.force_operand st unknown in
      (* [_ + m ≟ m] for a variable [m]: only zero returns [m] unchanged,
         as a successor would return a constructor. Upstream solves this
         by inverting the clauses of addition; it leaves a sum with any
         other fixed addend open. *)
      match
        ( (Term.global st id).Term.definition,
          Eval.force st right,
          Eval.force st unknown )
      with
      | ( Term.Function { Term.builtin = Some Term.Nat_plus; _ },
          Term.VRigid (addend, []),
          (Term.VFlex _ as unknown) )
        when addend = variable ->
          engine.unify st Spines.Solve level unknown (Term.VLit (Term.Nat 0));
          true
      | _ -> false)
  | ( Term.VCon (constructor, [ predecessor ]),
      [ Term.EApp right; Term.EApp unknown ] )
    when constructor = st.Term.nat_suc -> (
      let predecessor = Eval.force_operand st predecessor in
      let right = Eval.force_operand st right in
      let unknown = Eval.force_operand st unknown in
      match (Term.global st id).Term.definition with
      | Term.Function { Term.builtin = Some Term.Nat_plus; _ } -> (
          let right = Eval.force st right in
          let rigid_right =
            match right with
            | Term.VRigid _ -> true
            | Term.VBlocked (_, _, blocker) -> blocker = Term.rigid
            | _ -> false
          in
          match Eval.force st unknown with
          | Term.VFlex _ when rigid_right -> (
              let rec peel count result =
                Term.tick st;
                match Eval.force st result with
                | Term.VCon (constructor, [ predecessor ])
                  when constructor = st.nat_suc ->
                    let predecessor = Eval.force_operand st predecessor in
                    peel (count + 1) predecessor
                | value when engine.same st level value right ->
                    Some (count, Term.VLit (Term.Nat 0))
                | Term.VBlocked
                    (head, [ Term.EApp second; Term.EApp first ], blocker)
                  when let second = Eval.force_operand st second in
                       head = id && blocker = Term.rigid
                       && engine.same st level second right ->
                    let first = Eval.force_operand st first in
                    Some (count, first)
                | _ -> None
              in
              match peel 1 predecessor with
              | None -> false
              | Some (count, tail) ->
                  let rec successors count tail =
                    if count = 0 then tail
                    else (
                      Term.tick st;
                      successors (count - 1)
                        (Eval.apply st (Term.VCon (st.nat_suc, [])) tail))
                  in
                  engine.unify st Spines.Solve level unknown
                    (successors count tail);
                  true)
          | _ -> false)
      | _ -> false)
  | _ -> false

let rec applied_arguments st found = function
  | [] -> Some found
  | Term.EApp argument :: rest ->
      let argument = Eval.force_operand st argument in
      applied_arguments st (argument :: found) rest
  | Term.EProj _ :: _ -> None

(* A dependent pair can carry a partially applied family.
   Compare both copies at a fresh variable before inspecting
   the clause heads. Never infer injectivity from a prefix.
   Opening a function is an eta comparison, not another
   inversion. Stop as soon as a clause can be inspected. *)
let compare_unapplied (engine : Spines.engine) st level id spine ~count clauses
    other =
  let rec expand arity level supplied type_ left right =
    Term.tick st;
    if supplied = arity then (
      engine.unify st Spines.Solve level left right;
      true)
    else
      match Eval.force st type_ with
      | Term.VPi (binder, _, closure)
        when not (binder.Term.irrelevant || binder.erased) ->
          let fresh = Term.VRigid (level, []) in
          expand arity (level + 1) (supplied + 1)
            (Eval.instantiate st closure fresh)
            (Eval.apply st left fresh)
            (Eval.apply st right fresh)
      | _ -> false
  in
  match Eval.force st other with
  | Term.VBlocked (other_id, other_spine, _)
  | Term.VDef (other_id, other_spine)
    when id = other_id
         && List.compare_lengths spine other_spine = 0
         && clauses <> []
         && List.for_all
              (fun (clause : ClauseHeads.clause) -> clause.arity > count)
              clauses -> (
      let arity =
        List.fold_left
          (fun arity (clause : ClauseHeads.clause) -> min arity clause.arity)
          max_int clauses
      in
      match Spines.applied_type st (Term.global st id) spine with
      | type_ -> expand arity level count type_ (Term.VDef (id, spine)) other
      | exception Term.Mismatch -> false)
  | _ -> false

(* Compare the arguments of two calls when no clause returns the same head,
   and otherwise invert the only clause that can return the head of [other]. *)
let invert_by_head (engine : Spines.engine) st level id spine blocker arguments
    results other =
  let reduces_to_self = ClauseResults.can_return id results in
  match Eval.force st other with
  | Term.VBlocked (other_id, other_spine, other_blocker)
    when other_id = id
         && Variance.fixed_for_spine st other_blocker
         && not reduces_to_self ->
      engine.unify_stuck_spines st Spines.Solve level id spine other_spine;
      true
  | _ -> (
      match ClauseResults.value_head st other with
      | None -> false
      | Some (ClauseHeads.Head_constant head) when head = id && reduces_to_self
        ->
          false
      | Some head -> (
          match
            List.filter
              (fun (found, _) ->
                found = head || found = ClauseHeads.Head_unknown)
              results
          with
          | [] -> raise Term.Mismatch
          | [ (_, clause) ] ->
              invert_clause engine st level id spine blocker arguments clause
                other
          | _ -> false))

(* Upstream [useInjectivity] for [f us = v] with [f us] blocked on a
   metavariable and [v] not. Returns whether the equation was handled. *)
let use_injectivity (engine : Spines.engine) st level id spine blocker other =
  (* Agda makes a function with rewrite rules not injective. *)
  if Term.rewrite_uninvertible st id then false
  else
    match ClauseHeads.clause_inverse st id with
    | None -> false
    (* Upstream's [InversionDepthReached]: inverting an unsatisfiable
       equation such as [double ?x = suc (double ?y)] produces another one
       forever. Past the limit the equation waits, and a metavariable it
       would have solved is reported unsolved. *)
    | Some _
      when st.Term.inversion_depth >= st.max_inversion_depth
           || Trials.observed_arguments st >= st.max_inversion_depth ->
        false
    | Some clauses -> (
        match applied_arguments st [] spine with
        | None ->
            Unify_projected_calls.invert engine st level id spine blocker other
              clauses invert_clause
        | Some arguments -> (
            let count = List.length arguments in
            match
              List.map (ClauseResults.applied_head st count arguments) clauses
            with
            | exception Exit ->
                compare_unapplied engine st level id spine ~count clauses other
            | results
              when List.exists (ClauseResults.eta_result st) results
                   && (not
                         (ClauseResults.disjoint_result st id count results
                            other))
                   && not
                        (ClauseHeads.observable_pair st id count results other)
              ->
                false
            | results ->
                Unify_projected_calls.under_inversion st (fun () ->
                    invert_by_head engine st level id spine blocker arguments
                      results other)))

let unify_partial_functions (engine : Spines.engine) st (mode @ local) level
    left left_spine right right_spine =
  let left_entry = Term.global st left and right_entry = Term.global st right in
  (* A transport awaiting its source element is an ordinary function.
     Check both Pi types below before comparing the saturated calls. *)
  let transport id spine =
    match spine with
    | [ Term.EApp _; Term.EApp _; Term.EApp _ ] -> true
    | _ -> Eval.path_transport st id spine
  in
  (match (left_entry.Term.definition, right_entry.Term.definition) with
  | ( Term.Primitive (Term.Kan (Term.Transport, _)),
      Term.Function { Term.tree = Some _; _ } )
    when transport left left_spine ->
      ()
  | ( Term.Function { Term.tree = Some _; _ },
      Term.Primitive (Term.Kan (Term.Transport, _)) )
    when transport right right_spine ->
      ()
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)),
      Term.Function { Term.tree = Some _; _ } )
    when Eval.path_composition st left left_spine ->
      ()
  | ( Term.Function { Term.tree = Some _; _ },
      Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) )
    when Eval.path_composition st right right_spine ->
      ()
  | ( Term.Function { Term.tree = Some _; _ },
      Term.Function { Term.tree = Some _; _ } )
  | ( Term.Function { Term.tree = Some _; _ },
      Term.Datatype { Term.defined = true; _ } )
  | ( Term.Datatype { Term.defined = true; _ },
      Term.Function { Term.tree = Some _; _ } ) ->
      ()
  | _ -> raise Term.Mismatch);
  match
    ( Spines.applied_type st left_entry left_spine,
      Spines.applied_type st right_entry right_spine )
  with
  | Term.VDef (id, l), Term.VDef (other, r)
    when id = st.Term.faces.path && other = id ->
      (* Both checked definitions still await an interval pattern. The
         fresh variable is neutral, so path application runs their clauses. *)
      engine.unify_spine st mode level l r;
      let fresh = Term.VRigid (level, []) in
      engine.unify st mode (level + 1)
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh)
  | ( Term.VPi (left_binder, left_domain, left_codomain),
      Term.VPi (right_binder, right_domain, right_codomain) )
    when left_binder.Term.visibility = right_binder.Term.visibility
         && not (left_binder.irrelevant || right_binder.irrelevant) ->
      engine.unify st mode level left_domain right_domain;
      let fresh = Term.VRigid (level, []) in
      let inner = level + 1 in
      engine.unify st mode inner
        (Eval.instantiate st left_codomain fresh)
        (Eval.instantiate st right_codomain fresh);
      engine.unify st mode inner
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh)
  | _ -> raise Term.Mismatch

(* A generalized parameter can block a clause before its last argument.
   Compare the residual Pi types before applying both terms. Keep the
   original blocked call, and roll back if either comparison waits. *)
let frozen_eta (engine : Spines.engine) st level left right id spine fn args =
  let residual f xs = Spines.applied_type st (Term.global st f) xs in
  Trials.trial ~commit:true st (fun () ->
      match (residual id spine, residual fn args) with
      | (Term.VPi (binder, _, _) as blocked), (Term.VPi _ as partial)
        when not (binder.irrelevant || binder.erased) ->
          engine.unify st Spines.Solve level blocked partial;
          let fresh = Term.VRigid (level, []) in
          engine.unify st Spines.Solve (level + 1) (Eval.apply st left fresh)
            (Eval.apply st right fresh)
      | _ -> raise Term.Mismatch)
  = Trials.Fits

(* A record stored inside a type is a copy of the record in its definition.
   Two closed lambdas with the same syntax are equal whatever they captured. *)
let same_closed_lambda st x y =
  match (x, y) with
  | Term.VLam (p, c), Term.VLam (q, d) ->
      let left = Term.Lam (p, c.Term.body) in
      let right = Term.Lam (q, d.Term.body) in
      let closed term =
        let nodes = ref 256 in
        let reads = Term.term_reads nodes 0 term in
        Term.charge st (256 - max 0 !nodes);
        reads = 0
      in
      closed left && closed right
      && (Unify_bodies.with_comparison st ~depth:64 ~budget:256 (fun same ->
              same left right)
         [@nontail])
  | _ -> false

(* The field of a known record, such as [_<_] of a finished instance, is a
   projection only in form. In Agda such a call is headed by the definition
   of the record, so its remaining arguments can guide lossy inference.
   Without an unknown argument there is nothing to infer, and comparing the
   arguments can enter proofs that the field never reads. *)
let same_known_record st id left right =
  let receiver position spine =
    match List.nth_opt spine (List.length spine - 1 - position) with
    | Some (Term.EApp cell) -> (
        match Eval.force st (Eval.force_operand st cell) with
        | Term.VCon (constructor, (_ :: _ as fields)) ->
            Some (constructor, fields)
        | _ -> None)
    | _ -> None
  in
  let same_field x y =
    Unify_calls.same_arguments st [ Term.EApp x ] [ Term.EApp y ]
    || same_closed_lambda st (Eval.force_operand st x) (Eval.force_operand st y)
  in
  let unknown = function
    | Term.EApp cell -> (
        match Eval.expose_solution st cell.Term.operand_raw with
        | Term.VFlex (meta, _) -> not (Term.meta_solved st meta)
        | _ -> false)
    | Term.EProj _ -> false
  in
  let applied position spine =
    let count = List.length spine in
    count <= 64 && position + 1 < count
  in
  id >= 0
  && st.Term.call_inference = Term.Lossy
  && st.faces.path < 0 && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match (Term.global st id).Term.projection_status with
  | Term.Projection_at position
    when position >= 0 && applied position left && applied position right
         && (List.exists unknown left || List.exists unknown right) -> (
      match (receiver position left, receiver position right) with
      | Some (a, xs), Some (b, ys) ->
          a = b
          && List.compare_lengths xs ys = 0
          && List.for_all2 same_field xs ys
      | _ -> false)
  | _ -> false

let compare_calls (engine : Spines.engine) st level left right =
  Term.tick st;
  Term.enter st;
  let solved = st.solved in
  let expose value =
    let image = Eval.expose_solution st value in
    if image == value then value else Eval.resolve_call st image
  in
  let x = expose left and y = expose right in
  let result =
    let #(lhs, rhs) = ClauseHeads.aligned_calls st x y in
    match (lhs, rhs) with
    | ( Term.VCall (f, xs, Term.VCon (p, _ :: _ :: _ :: _)),
        Term.VCall (g, ys, Term.VCon (q, _ :: _ :: _ :: _)) )
      when f <> g && p = q && (x != left || y != right) ->
        Unify_projected_calls.same_builder engine st level f xs g ys
    (* A solution can expose equal calls before the polarity analysis. *)
    | Term.VCall _, Term.VCall _
      when (x != left || y != right)
           && st.call_inference = Term.Lossy
           && Unify_calls.same_call st x y ->
        true
    | Term.VCall (id, xs, a), Term.VCall (other, ys, b)
    | Term.VCall (id, xs, a), (Term.VBlocked (other, ys, _) as b)
    | (Term.VBlocked (id, xs, _) as a), Term.VCall (other, ys, b)
    | (Term.VBlocked (id, xs, _) as a), (Term.VBlocked (other, ys, _) as b)
      when id = other
           && ClauseHeads.infer_call st id x y
           && ((not (ClauseHeads.may_be_projection_like st id))
              || same_known_record st id xs ys) ->
        Trials.trial ~commit:true st (fun () ->
            let before = st.postponed and solved = st.solved in
            let metas = st.meta_count in
            engine.unify_call_spines st level id xs ys;
            (* A later argument can solve a head or a join. A remaining
               delay still rolls back the whole trial. *)
            (match st.postponed with
            | q :: _
              when st.solved > solved
                   && Trials.retryable st level before
                   &&
                   match (q.left, q.right) with
                   | Term.VFlex (m, _), _ | _, Term.VFlex (m, _) ->
                       Term.meta_solved st m
                   | _ -> Trials.joined_levels q.left q.right ->
                st.postponed <- before;
                Trials.retry st q (fun () ->
                    engine.unify_argument st Spines.Solve level q.left q.right)
            | _ -> ());
            (* Spines that were already equal, with every argument compared
               and nothing assigned, give equal images by congruence. Agda's
               first-order shortcut in [compareAs] stops there in every
               case. With assignments, require direct evidence that the
               images merely forward these same arguments. *)
            if st.postponed != before then ()
            else if
              st.meta_count = metas
              && (st.solved = solved
                 || st.call_inference = Term.Lossy
                    && st.operand_capture = None
                    && (not (Eval.rewriting_active st))
                    && Paths.forwarded_path st xs a
                    && Paths.forwarded_path st ys b)
              && Variance.nonvariant_arguments st id = 0
            then ()
              (* A solution can make the complete inputs equal even when
               the trial skipped nonvariant positions. Read them again
               before comparing the fields of both images. *)
            else if
              st.solved > solved && st.meta_count = metas
              &&
              match (a, b) with
              | Term.VCon (p, _ :: _ :: _ :: _), Term.VCon (q, _ :: _ :: _ :: _)
                ->
                  p = q
                  && Unify_projected_calls.same_builder engine st level id xs id
                       ys
              | _ -> false
            then ()
            else
              (* This check cannot solve. Keep completed lambda reads local
                 to the trial, including any mode-dependent comparison. *)
              engine.unify st (Spines.inspect st) level a b [@nontail])
        = Trials.Fits
    | Term.VFlex (m, sp), (Term.VCall _ as v)
    | (Term.VCall _ as v), Term.VFlex (m, sp) ->
        (* Leave solved aliases for ordinary conversion. *)
        (not (Term.meta_solved st m)) && Metavariables.assign st level m sp v
    | _ -> false
  in
  st.depth <- st.depth - 1;
  if
    st.call_inference = Term.Lossy
    && st.solved = solved && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then #(result, x, y)
  else #(result, left, right)

let lossy_compare engine st level left right =
  let #(ok, _, _) = compare_calls engine st level left right in
  ok
