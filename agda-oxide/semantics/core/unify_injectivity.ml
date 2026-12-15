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
let rec invert_successor_sum engine st level id spine result =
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
          engine.Unify_spines.unify st Unify_spines.Solve level unknown
            (Term.VLit (Term.Nat 0));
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
                | value when engine.Unify_spines.same st level value right ->
                    Some (count, Term.VLit (Term.Nat 0))
                | Term.VBlocked
                    (head, [ Term.EApp second; Term.EApp first ], blocker)
                  when let second = Eval.force_operand st second in
                       head = id && blocker = Term.rigid
                       && engine.Unify_spines.same st level second right ->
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
                  engine.Unify_spines.unify st Unify_spines.Solve level unknown
                    (successors count tail);
                  true)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Upstream [headSymbol'] of a value: a stuck application counts by its
   function, a variable by itself. A value blocked on a metavariable has no
   head yet. *)
and value_head st value =
  match Eval.force st value with
  | Term.VCall _ | Term.VField_transport _ -> assert false
  | Term.VBlocked (id, _, blocker)
    when Unify_variance.settled st blocker = Term.rigid ->
      Some (Unify_clause_heads.Head_constant id)
  | Term.VDef (id, _) when id <> Term.erased ->
      Some (Unify_clause_heads.Head_constant id)
  | Term.VCon (constructor, _) ->
      Some (Unify_clause_heads.Head_constant constructor)
  | Term.VLit literal -> (
      match Unify_clause_heads.literal_head st literal with
      | Unify_clause_heads.Head_unknown -> None
      | head -> Some head)
  | Term.VRigid (variable, _) -> Some (Unify_clause_heads.Head_rigid variable)
  | Term.VPi _ -> Some Unify_clause_heads.Head_pi
  | Term.VSort _ -> Some Unify_clause_heads.Head_sort
  | Term.VDef _ | Term.VBlocked _ | Term.VFlex _ | Term.VLam _ | Term.VLevel _
    ->
      None

(* Upstream [useInjectivity] for [f us = v] with [f us] blocked on a
   metavariable and [v] not. Returns whether the equation was handled. *)
and use_injectivity engine st level id spine blocker other =
  (* Agda makes a function with rewrite rules not injective. *)
  if Term.rewrite_uninvertible st id then false
  else
    match Unify_clause_heads.clause_inverse st id with
    | None -> false
    (* Upstream's [InversionDepthReached]: inverting an unsatisfiable
       equation such as [double ?x = suc (double ?y)] produces another one
       forever. Past the limit the equation waits, and a metavariable it
       would have solved is reported unsolved. *)
    | Some _
      when st.Term.inversion_depth >= st.max_inversion_depth
           || st.argument_depth >= st.max_inversion_depth ->
        false
    | Some clauses -> (
        let rec arguments found = function
          | [] -> Some found
          | Term.EApp argument :: rest ->
              let argument = Eval.force_operand st argument in
              arguments (argument :: found) rest
          | Term.EProj _ :: _ -> None
        in
        match arguments [] spine with
        | None -> false
        | Some arguments -> (
            let count = List.length arguments in
            (* Upstream [isSuperRigid]: a head that no further argument can
             eliminate. *)
            let super_rigid = function
              | Unify_clause_heads.Head_pi | Unify_clause_heads.Head_sort
              | Unify_clause_heads.Head_rigid _
              | Unify_clause_heads.Head_unknown ->
                  true
              | Unify_clause_heads.Head_argument _ -> false
              | Unify_clause_heads.Head_constant id -> (
                  match (Term.global st id).Term.definition with
                  | Term.Axiom | Term.Datatype _ -> true
                  | Term.Constructor { Term.datatype; Term.fields; _ } ->
                      fields = 0
                      || not (Term.datatype_info st datatype).Term.record
                  | Term.Function _ | Term.Primitive _ -> false)
            in
            let instantiate_head (clause : Unify_clause_heads.clause) =
              if clause.arity > count then raise_notrace Exit;
              let head =
                match clause.result with
                | Unify_clause_heads.Head_argument position -> (
                    match value_head st (List.nth arguments position) with
                    | None -> raise_notrace Exit
                    | Some head -> head)
                | head -> head
              in
              if count > clause.arity && not (super_rigid head) then
                (Unify_clause_heads.Head_unknown, clause)
              else (head, clause)
            in
            (* An eta record result is compared by its fields, and upstream
             skips the comparison entirely when they are all irrelevant.
             Without the type at hand, leave such an equation open. *)
            let eta_result = function
              | Unify_clause_heads.Head_constant id, _ -> (
                  match (Term.global st id).Term.definition with
                  | Term.Constructor { Term.datatype; _ } ->
                      Term.eta_record st datatype
                  | _ -> false)
              | _ -> false
            in
            (* An eta record cannot be the ordinary constructor opposite
               this call. Require exact saturation and visible, fixed
               constructor results before trying the unique clause. *)
            let disjoint_result clauses =
              let visible (_, (clause : Unify_clause_heads.clause)) =
                Term.tick st;
                clause.arity = count
                &&
                match clause.result with
                | Unify_clause_heads.Head_constant c -> (
                    match Term.global st c with
                    | {
                     Term.sealed = false;
                     Term.definition = Term.Constructor { Term.datatype; _ };
                     _;
                    } ->
                        (not (Term.global st datatype).Term.sealed)
                        && (Term.datatype_info st datatype).Term.defined
                    | _ -> false)
                | _ -> false
              in
              match Eval.force st other with
              | Term.VCon (ctor, fields)
                when st.operand_capture = None
                     && (not (Eval.rewriting_active st))
                     && (not (Term.global st id).Term.sealed)
                     && not (Term.global st ctor).Term.sealed ->
                  let info = Term.constructor_info st ctor in
                  (not (Term.global st info.Term.datatype).Term.sealed)
                  && (not (Term.datatype_info st info.datatype).Term.record)
                  && List.compare_length_with fields info.fields = 0
                  && List.for_all visible clauses
                  && List.exists
                       (fun (head, _) ->
                         head = Unify_clause_heads.Head_constant ctor)
                       clauses
              | _ -> false
            in
            match List.map instantiate_head clauses with
            | exception Exit -> (
                (* A dependent pair can carry a partially applied family.
                   Compare both copies at a fresh variable before inspecting
                   the clause heads. Never infer injectivity from a prefix. *)
                match Eval.force st other with
                | Term.VBlocked (other_id, other_spine, _)
                | Term.VDef (other_id, other_spine)
                  when id = other_id
                       && List.compare_lengths spine other_spine = 0
                       && clauses <> []
                       && List.for_all
                            (fun (clause : Unify_clause_heads.clause) ->
                              clause.arity > count)
                            clauses -> (
                    (* Opening a function is an eta comparison, not another
                       inversion. Stop as soon as a clause can be inspected. *)
                    let arity =
                      List.fold_left
                        (fun n (clause : Unify_clause_heads.clause) ->
                          min n clause.arity)
                        max_int clauses
                    in
                    let rec expand level supplied type_ left right =
                      Term.tick st;
                      if supplied = arity then (
                        engine.Unify_spines.unify st Unify_spines.Solve level
                          left right;
                        true)
                      else
                        match Eval.force st type_ with
                        | Term.VPi (binder, _, closure)
                          when not (binder.Term.irrelevant || binder.erased) ->
                            let fresh = Term.VRigid (level, []) in
                            expand (level + 1) (supplied + 1)
                              (Eval.instantiate st closure fresh)
                              (Eval.apply st left fresh)
                              (Eval.apply st right fresh)
                        | _ -> false
                    in
                    match
                      Unify_spines.applied_type st (Term.global st id) spine
                    with
                    | type_ ->
                        expand level count type_ (Term.VDef (id, spine)) other
                    | exception Term.Mismatch -> false)
                | _ -> false)
            | clauses
              when List.exists eta_result clauses
                   && not (disjoint_result clauses) ->
                false
            | clauses -> (
                let reduces_to_self =
                  List.exists
                    (fun (head, _) ->
                      head = Unify_clause_heads.Head_unknown
                      || head = Unify_clause_heads.Head_constant id)
                    clauses
                in
                let inverted () =
                  match Eval.force st other with
                  | Term.VBlocked (other_id, other_spine, blocker)
                    when other_id = id
                         && Unify_variance.fixed_for_spine st blocker
                         && not reduces_to_self ->
                      engine.Unify_spines.unify_stuck_spines st
                        Unify_spines.Solve level id spine other_spine;
                      true
                  | _ -> (
                      match value_head st other with
                      | None -> false
                      | Some (Unify_clause_heads.Head_constant head)
                        when head = id && reduces_to_self ->
                          false
                      | Some head -> (
                          match
                            List.filter
                              (fun (found, _) ->
                                found = head
                                || found = Unify_clause_heads.Head_unknown)
                              clauses
                          with
                          | [] -> raise Term.Mismatch
                          | [ (_, clause) ] ->
                              invert_clause engine st level id spine blocker
                                arguments clause other
                          | _ -> false))
                in
                let depth = st.inversion_depth in
                st.inversion_depth <- depth + 1;
                match inverted () with
                | result ->
                    st.inversion_depth <- depth;
                    result
                | exception error ->
                    st.inversion_depth <- depth;
                    raise error)))

(* Upstream [invertFunction]: equate the blocked arguments with the clause's
   patterns, with fresh metavariables for its variables, and compare the
   unfolded call with [other]. If the call does not unfold, the assignments
   are undone and the equation waits. A mismatch fails the equation, as no
   other clause could produce the head of [other]. *)
and invert_clause engine st level id spine blocker arguments
    (clause : Unify_clause_heads.clause) other =
  let context =
    let rec go variable spine =
      if variable = level then spine
      else
        go (variable + 1)
          (Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: spine)
    in
    go 0 []
  in
  (* Upstream makes the pattern variables metavariables over the whole
     context and prunes them when the solution of a blocking metavariable
     cannot see it. Giving a variable the arguments of the metavariable it
     is first compared with is the result of that pruning. *)
  let variables = Array.make clause.variables None in
  let rec build scope = function
    | Unify_clause_heads.Any number -> (
        match variables.(number) with
        | Some value -> value
        | None ->
            let value = Term.VFlex (Term.fresh_meta st, scope) in
            variables.(number) <- Some value;
            value)
    | Unify_clause_heads.Literal literal -> Term.VLit literal
    | Unify_clause_heads.Constructor (constructor, patterns) ->
        Term.VCon
          ( constructor,
            List.rev_map
              (fun pattern -> { Term.operand_raw = build scope pattern })
              patterns )
    | Unify_clause_heads.Dot (term, bounds) ->
        Eval.eval st (List.map (bound scope) bounds) term
  and bound scope = function
    | Unify_clause_heads.Pattern pattern ->
        { Term.operand_raw = build scope pattern }
    | Unify_clause_heads.Let (term, bounds) ->
        { Term.operand_raw = Eval.eval st (List.map (bound scope) bounds) term }
    | Unify_clause_heads.Unused -> { Term.operand_raw = Term.VLit (Term.Nat 0) }
  in

  let compare ~dots position pattern =
    let argument = List.nth arguments position in
    match pattern with
    | Unify_clause_heads.Any number when not dots -> (
        (* A variable stands for its argument unless a pattern has already
           used it. *)
        match variables.(number) with
        | None -> variables.(number) <- Some argument
        | Some value ->
            engine.Unify_spines.unify st Unify_spines.Solve level argument value
        )
    | (Unify_clause_heads.Constructor _ | Unify_clause_heads.Literal _)
      when not dots ->
        let scope =
          match Eval.force st argument with
          | Term.VFlex (_, scope) -> scope
          | _ -> context
        in
        engine.Unify_spines.unify st Unify_spines.Solve level argument
          (build scope pattern)
    | Unify_clause_heads.Dot _ when dots ->
        engine.Unify_spines.unify st Unify_spines.Solve level argument
          (build context pattern)
    | Unify_clause_heads.Any _ | Unify_clause_heads.Constructor _
    | Unify_clause_heads.Literal _ | Unify_clause_heads.Dot _ ->
        ()
  in
  (* Upstream compares the arguments with the patterns at the function's
     type. A constructor's implicit field that its datatype's indices fix,
     as [n] in [suc {n} zero : Fin 2], is a dot pattern there; here it is
     solved by comparing the constructor's type with the argument's. *)
  let rec along position type_ check = function
    | [] -> type_
    | argument :: rest -> (
        match Eval.force st type_ with
        | Term.VPi (_, domain, closure) ->
            check position argument domain;
            along (position + 1)
              (Eval.instantiate st closure argument)
              check rest
        | _ -> type_)
  in
  let rec typed_constructor _ value type_ =
    match (Eval.force st value, Eval.force st type_) with
    | Term.VCon (constructor, fields), (Term.VDef (data, spine) as expected)
      when (Term.constructor_info st constructor).Term.datatype = data -> (
        let rec take count = function
          | Term.EApp argument :: rest when count > 0 ->
              let argument = Eval.force_operand st argument in
              argument :: take (count - 1) rest
          | _ -> []
        in
        let parameters =
          take (Term.datatype_info st data).Term.parameters (List.rev spine)
        in
        let applied =
          along 0 (Term.global st constructor).Term.type_value
            (fun _ _ _ -> ())
            parameters
        in
        let result =
          along 0 applied typed_constructor (Eval.rev_values st fields [])
        in
        let depth = st.Term.depth in
        try
          engine.Unify_spines.unify st Unify_spines.Solve level result expected
        with Term.Mismatch -> st.depth <- depth)
    | _ -> ()
  in
  let typed_constructors () =
    ignore
      (along 0 (Term.global st id).Term.type_value
         (fun position argument domain ->
           match List.nth_opt clause.patterns position with
           | Some (Unify_clause_heads.Constructor _) ->
               typed_constructor position argument domain
           | _ -> ())
         arguments)
  in
  let outer = st.solution_trail in
  let count = st.meta_count and solved = st.solved in
  let postponed = st.postponed and depth = st.depth and origin = st.origin in
  let rollback () =
    List.iter
      (fun (meta, previous) -> st.metas.(meta).Term.solution <- previous)
      (Option.get st.solution_trail);
    if st.meta_count > count then
      Array.fill st.metas count (st.meta_count - count) (Term.dummy_meta ());
    st.meta_count <- count;
    st.solved <- solved;
    st.postponed <- postponed;
    st.depth <- depth;
    st.origin <- origin;
    st.solution_trail <- outer
  in
  let commit () =
    match outer with
    | None -> st.solution_trail <- None
    | Some earlier ->
        st.solution_trail <- Some (Option.get st.solution_trail @ earlier)
  in
  st.solution_trail <- Some [];
  match
    (* Unify_clause_heads.Dot patterns come last, once the variables they use stand for
       parts of the arguments. *)
    List.iteri (compare ~dots:false) clause.patterns;
    List.iteri (compare ~dots:true) clause.patterns;
    typed_constructors ();
    Eval.force st (Term.VBlocked (id, spine, blocker))
  with
  | Term.VBlocked (again, _, _) when again = id ->
      rollback ();
      false
  | reduced ->
      commit ();
      engine.Unify_spines.unify st Unify_spines.Solve level reduced other;
      true
  | exception error ->
      rollback ();
      raise error

let unify_partial_functions engine st (mode @ local) level left left_spine right
    right_spine =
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
    ( Unify_spines.applied_type st left_entry left_spine,
      Unify_spines.applied_type st right_entry right_spine )
  with
  | Term.VDef (id, l), Term.VDef (other, r)
    when id = st.Term.faces.path && other = id ->
      (* Both checked definitions still await an interval pattern. The
         fresh variable is neutral, so path application runs their clauses. *)
      engine.Unify_spines.unify_spine st mode level l r;
      let fresh = Term.VRigid (level, []) in
      engine.Unify_spines.unify st mode (level + 1)
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh)
  | ( Term.VPi (left_binder, left_domain, left_codomain),
      Term.VPi (right_binder, right_domain, right_codomain) )
    when left_binder.Term.visibility = right_binder.Term.visibility
         && not (left_binder.irrelevant || right_binder.irrelevant) ->
      engine.Unify_spines.unify st mode level left_domain right_domain;
      let fresh = Term.VRigid (level, []) in
      let inner = level + 1 in
      engine.Unify_spines.unify st mode inner
        (Eval.instantiate st left_codomain fresh)
        (Eval.instantiate st right_codomain fresh);
      engine.Unify_spines.unify st mode inner
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh)
  | _ -> raise Term.Mismatch

let lossy_compare engine st level left right =
  Term.tick st;
  Term.enter st;
  let expose = function
    | Term.VFlex (meta, spine) as v -> (
        match st.Term.metas.(meta).Term.solution with
        | None -> v
        | Some solution -> Eval.apply_spine st solution spine)
    | v -> v
  in
  let result =
    match (expose left, expose right) with
    | Term.VCall (id, xs, a), Term.VCall (other, ys, b)
      when id = other
           && Term.infer_arguments st.call_inference id
           && not (Unify_clause_heads.may_be_projection_like st id) ->
        Unify_trials.trial ~commit:true st (fun () ->
            let before = st.postponed and solved = st.solved in
            let metas = st.meta_count in
            engine.Unify_spines.unify_stuck_spines st Unify_spines.Solve level
              id xs ys;
            (* Pruning an argument can solve its head but leave that same
               equation pending. Retry that single direct argument once
               before checking the image. Any remaining delay still
               rolls the trial back, including the pruning. *)
            (match st.postponed with
            | q :: tail
              when st.call_inference = Term.Lossy
                   && tail == before && st.solved > solved
                   && (not q.Term.guarded) && q.level = level
                   && q.inversion = st.inversion_depth
                   && q.arguments = st.argument_depth + 1
                   &&
                   match (q.left, q.right) with
                   | Term.VFlex (m, _), _ | _, Term.VFlex (m, _) ->
                       Term.meta_solved st m
                   | _ -> false ->
                st.postponed <- before;
                engine.Unify_spines.unify_argument st Unify_spines.Solve level
                  q.left q.right
            | _ -> ());
            (* Spines that were already equal, with every argument compared
               and nothing assigned, give equal images by congruence. Agda's
               first-order shortcut in [compareAs] stops there in every
               case. With assignments, require direct evidence that the
               images merely forward these same arguments. *)
            if
              st.meta_count = metas && st.postponed == before
              && (st.solved = solved
                 || st.call_inference = Term.Lossy
                    && st.operand_capture = None
                    && (not (Eval.rewriting_active st))
                    && Unify_paths.forwarded_path st xs a
                    && Unify_paths.forwarded_path st ys b)
              && Unify_variance.nonvariant_arguments st id = 0
            then ()
            else
              (* This check cannot solve. Keep completed lambda reads local
                 to the trial, including any mode-dependent comparison. *)
              engine.Unify_spines.unify st (Unify_spines.inspect st) level a b
              [@nontail])
        = Unify_trials.Fits
    | Term.VFlex (m, sp), (Term.VCall _ as v)
    | (Term.VCall _ as v), Term.VFlex (m, sp) ->
        Unify_metavariables.assign st level m sp v
    | _ -> false
  in
  st.depth <- st.depth - 1;
  result
