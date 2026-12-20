(* A projection in the hole's own spine stops neutral pruning. With
   rewriting disabled, a constructor argument cannot become neutral
   either. Test raw operands before reading back the proposed solution. *)
let rec blocks_pruning st = function
  | [] -> false
  | (Term.EProj _ | Term.EApp { Term.operand_raw = Term.VCon _ }) :: _ -> true
  | _ :: rest ->
      Term.tick st;
      blocks_pruning st rest

let max_polarity_arguments = Sys.int_size - 1

(* Recover the neutral prefix of [λ x y → F i x y] for pruning. The
   spine is reversed. Require each fresh variable exactly in its final
   argument position, with only older variables in the retained prefix. *)
let eta_prefix st level value =
  let rec older = function
    | [] -> true
    | Term.EApp operand :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st operand) with
        | Term.VRigid (slot, []) when slot < level -> older rest
        | _ -> false)
    | Term.EProj _ :: _ -> false
  in
  let rec projected = function
    | Term.EProj _ :: _ -> true
    | Term.EApp _ :: rest ->
        Term.tick st;
        projected rest
    | [] -> false
  in
  let rec drop scope spine =
    if scope = level then Some spine
    else
      match spine with
      | Term.EApp operand :: rest -> (
          Term.tick st;
          match Eval.force st (Eval.force_operand st operand) with
          | Term.VRigid (slot, []) when slot = scope - 1 -> drop slot rest
          | _ -> None)
      | _ -> None
  in
  let rec peel scope = function
    | Term.VLam (binder, body) when not (binder.irrelevant || binder.erased) ->
        Term.tick st;
        let result = Eval.instantiate st body (Term.VRigid (scope, [])) in
        peel (scope + 1) (Eval.force st result)
    (* In [fun x -> (r args).f i x], the receiver or i may use x.
       Inspect the whole prefix before moving it outside the lambda. *)
    | Term.VRigid (head, spine) when head < level -> (
        match drop scope spine with
        | Some rest when projected rest ->
            let prefix = Term.VRigid (head, rest) in
            if Term.free_in_prefix (scope - level) (Eval.quote st scope prefix)
            then value
            else prefix
        | _ -> value)
    | Term.VDef (head, spine) -> (
        match drop scope spine with
        | Some rest when older rest -> Term.VDef (head, rest)
        | _ -> value)
    | Term.VBlocked (head, spine, blocker) when blocker = Term.rigid -> (
        match drop scope spine with
        | Some rest when older rest -> (
            let arguments =
              List.rev_map
                (function
                  | Term.EApp operand -> Eval.force_operand st operand
                  | Term.EProj _ -> assert false)
                rest
            in
            match Eval.force st (Eval.apply_global st head arguments) with
            | Term.VBlocked (id, _, reason) as prefix
              when head = id && reason = Term.rigid ->
                prefix
            | _ -> value)
        | _ -> value)
    | _ -> value
  in
  peel level value

let rec application_head = function
  | Term.App (fn, _) -> application_head fn
  | head -> head

let read_solution st size term =
  let env =
    List.init size (fun index ->
        { Term.operand_raw = Term.VRigid (size - 1 - index, []) })
  in
  Eval.quote st size (Eval.eval st env term)

(* [term] under [size] variables, with each solved metavariable replaced by
   its solution. Every prefix of a call has the same head, so inspect it
   once. Only arguments and other subterms can introduce new heads. *)
let rec instantiate_solved st size term =
  match application_head term with
  | Term.Meta meta when Term.meta_solved st meta -> read_solution st size term
  | _ -> instantiate_arguments st size term

and instantiate_arguments st size term =
  match term with
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      term
  | Term.Lam (binder, body) ->
      Term.Lam (binder, instantiate_solved st (size + 1) body)
  | Term.Pi (binder, domain, body) ->
      Term.Pi
        ( Term.map_binder_terms (instantiate_solved st size) binder,
          instantiate_solved st size domain,
          instantiate_solved st (size + 1) body )
  | Term.App (fn, argument) ->
      let argument' = instantiate_solved st size argument in
      let fn' = instantiate_arguments st size fn in
      if fn' == fn && argument' == argument then term
      else Term.App (fn', argument')
  | Term.Proj (record, field, projection) ->
      Term.Proj (instantiate_solved st size record, field, projection)
  | Term.Sort (Term.Universe level) ->
      Term.Sort (Term.Universe (instantiate_solved st size level))
  | Term.Sort (Term.Proposition level) ->
      Term.Sort (Term.Proposition (instantiate_solved st size level))
  | Term.Sort (Term.Strict level) ->
      Term.Sort (Term.Strict (instantiate_solved st size level))

(* A function with one clause and no match only renames its result; upstream
   [reduceHead] unfolds such aliases. *)
let rec alias_body arity = function
  | Term.Bind rest -> alias_body (arity + 1) rest
  | Term.Body body -> Some (arity, body)
  | _ -> None

(* An alias can bind parameters in the clause or in its right-hand side. *)
let rec alias_parameters count = function
  | Term.Lam (_, body) -> alias_parameters (count + 1) body
  | body -> (count, body)

type calls =
  | Inspect
  | Stop
  | Return_to of int
  | Fields of { owner : int; fields : int iarray; unused : int; arity : int }

type forwarding = Alias of Term.term list | Branch of Term.term list | Other

let returns_to calls callee =
  match calls with
  | Return_to owner -> owner = callee
  | Inspect | Stop | Fields _ -> false

(* A lifted let receives its entire context. A pattern lambda also
   receives a final scrutinee, supplied later by the consumer. *)
let forwarding st callee call =
  let rec collect count arguments tree call =
    Term.tick st;
    match (tree, call) with
    | Term.Bind rest, Term.App (fn, argument)
      when count < max_polarity_arguments ->
        collect (count + 1) (argument :: arguments) rest fn
    | Term.Body _, Term.Def _ -> Alias arguments
    | Term.Bind (Term.Split { slot; _ }), Term.Def _ when slot = count ->
        Branch arguments
    | _ -> Other
  in
  match Term.global st callee with
  | {
   Term.sealed = false;
   Term.definition =
     Term.Function
       { Term.tree = Some (Term.Bind _ as tree); Term.builtin = None; _ };
   _;
  }
    when Term.rewrite_rules_for st callee = [] ->
      collect 0 [] tree call
  | _ -> Other

(* Completed groups depend only on earlier definitions. Withholding
   or rolling back evidence changes the retraction count. *)
let completed_fields st owner tree fields (analyse @ local) =
  let scope = st.Term.scope in
  let limit = scope.completed_globals in
  if
    owner >= limit || st.operand_capture <> None || scope.reading_line
    || Eval.rewriting_active st
    || not (Iarray.for_all (fun i -> i < limit) fields)
  then analyse ()
  else
    let slot = owner land 7 in
    match scope.field_groups.(slot) with
    | Some (id, source, epoch, result)
      when id = owner && source == tree && epoch = st.retractions ->
        Term.tick st;
        result
    | _ ->
        let before = st.fuel in
        let result = analyse () in
        if before - st.fuel > 64 then
          scope.field_groups.(slot) <- Some (owner, tree, st.retractions, result);
        result

(* [Agda.TypeChecking.Polarity.computePolarity]: a nonvariant slot
   is unused by every clause, later used domain and the result type.
   For eta matches and computed values, only observed fields or terms
   contribute. Slots beyond a clause's patterns are used. *)
let rec compute_nonvariant ~calls st id =
  match (Term.global st id).Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = None; _ } ->
      let used = ref 0 and patterns = ref max_int in
      let mark mask = used := !used lor mask in
      (* Every argument counts for a slot the tree does not bind. *)
      let slot slots index =
        match List.nth_opt slots index with Some mask -> mask | None -> -1
      in
      let rec mentions slots depth mask = function
        | Term.Var index ->
            if index >= depth then mask lor slot slots (index - depth) else mask
        | Term.Def _ | Term.Con _ | Term.Lit _
        | Term.Sort
            ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
            | Term.Interval_universe | Term.Level_universe | Term.Size_universe
              ) ->
            mask
        | Term.Meta meta as term ->
            if Term.meta_solved st meta then solved slots depth mask term
            else mask
        | Term.Lam (_, body) -> mentions slots (depth + 1) mask body
        | Term.Pi (binder, domain, body) ->
            let mask =
              match calls with
              | Fields _ ->
                  let found = ref mask in
                  ignore
                    (Term.binder_uses
                       (fun t ->
                         found := mentions slots depth !found t;
                         false)
                       binder);
                  !found
              | _ -> mask
            in
            mentions slots (depth + 1) (mentions slots depth mask domain) body
        | Term.App _ as call -> (
            match (application_head call, calls) with
            | Term.Def callee, Fields p
              when callee = p.owner || Iarray.exists (Int.equal callee) p.fields
              ->
                let args = snd (Term.spine_view [] call) in
                if List.compare_length_with args p.arity >= 0 then
                  forwarded slots depth mask p.unused args
                else mentions_spine slots depth mask call
            | Term.Def callee, _ when callee = id || returns_to calls callee ->
                recursive slots depth mask 0 (-1)
                  (snd (Term.spine_view [] call))
            | Term.Def callee, Inspect when callee >= 0 -> (
                match forwarding st callee call with
                | Alias arguments ->
                    let unused = compute_nonvariant ~calls:Stop st callee in
                    forwarded slots depth mask unused arguments
                | Branch arguments
                  when (not (Term.global st id).Term.sealed)
                       && Term.rewrite_rules_for st id = [] ->
                    let unused =
                      compute_nonvariant ~calls:(Return_to id) st callee
                    in
                    recursive slots depth mask 0 unused arguments
                | Branch _ | Other -> mentions_spine slots depth mask call)
            | Term.Meta meta, _ when Term.meta_solved st meta ->
                solved slots depth mask call
            | _ -> mentions_spine slots depth mask call)
        | Term.Proj (record, _, _)
        | Term.Sort
            (Term.Universe record | Term.Proposition record | Term.Strict record)
          ->
            mentions slots depth mask record
      (* A clause keeps the metavariables solved after it was checked, and
         each is applied to every variable in scope. Upstream instantiates
         them before it computes polarity, so their solutions count. *)
      and solved slots depth mask term =
        mentions slots depth mask
          (read_solution st (List.length slots + depth) term)
      and forwarded slots depth mask unused = function
        | [] -> mask
        | argument :: rest ->
            let mask =
              if unused land 1 = 0 then mentions slots depth mask argument
              else mask
            in
            forwarded slots depth mask (unused lsr 1) rest
      and mentions_spine slots depth mask = function
        | Term.App (fn, argument) ->
            mentions slots depth (mentions_spine slots depth mask fn) argument
        | head -> mentions slots depth mask head
      (* A recursive call that passes an argument on in its own position does
         not use it. Upstream's occurrence graph reaches the same fixpoint:
         the edge from the argument back to itself adds no occurrence. *)
      (* Across a branch helper, both edges must preserve the position.
         A permutation could feed a different, observed parameter. *)
      and recursive slots depth mask position unused = function
        | [] -> mask
        | (Term.Var index as argument) :: rest ->
            let own =
              index >= depth
              && position < max_polarity_arguments
              && unused land (1 lsl position) <> 0
              && slot slots (index - depth) = 1 lsl position
            in
            let mask =
              if own then mask else mentions slots depth mask argument
            in
            recursive slots depth mask (position + 1) unused rest
        | argument :: rest ->
            recursive slots depth
              (mentions slots depth mask argument)
              (position + 1) unused rest
      in
      (* A reachable clause bounds the arity from above. Later clauses
         can only lower that bound and add uses. Once every bit in the
         remaining prefix is used, no sibling can make one nonvariant. *)
      let rec walk slots bound = function
        | Term.Body body ->
            Term.tick st;
            mark (mentions slots 0 0 body);
            patterns := min !patterns bound;
            let arity = min !patterns max_polarity_arguments in
            lnot !used land ((1 lsl arity) - 1) = 0
        | Term.Bind rest ->
            let mask =
              if bound < max_polarity_arguments then 1 lsl bound else 0
            in
            walk (mask :: slots) (bound + 1) rest
        | Term.Bound (term, rest) ->
            walk (mentions slots 0 0 term :: slots) bound rest
        | Term.Unreachable -> false
        | Term.Copattern { record; fields } ->
            let rec direct = function
              | Term.Bind rest -> direct rest
              | Term.Copattern _ -> true
              | _ -> false
            in
            let visible field =
              Term.tick st;
              field >= 0
              &&
              match Term.global st field with
              | {
               Term.sealed = false;
               definition = Term.Function { tree = Some _; builtin = None; _ };
               _;
              } ->
                  Term.rewrite_rules_for st field = []
              | _ -> false
            in
            let unused =
              match calls with
              | Inspect
                when bound > 0
                     && bound <= max_polarity_arguments
                     && Iarray.length fields > 0
                     && Iarray.length fields <= 16
                     && direct tree && visible id
                     && (not (Term.global st record).sealed)
                     && Iarray.for_all visible fields ->
                  completed_fields st id tree fields (fun () ->
                      shared_fields ~check_owner:true st id bound fields)
              | Fields p when id = p.owner && fields == p.fields -> p.unused
              | _ -> 0
            in
            mark (lnot unused);
            patterns := min !patterns bound;
            true
        | Term.Split_literal { slot = position; cases; fallback } ->
            mark (slot slots (List.length slots - 1 - position));
            walk slots bound fallback
            || Iarray.exists
                 (fun (_, subtree) -> walk slots bound subtree)
                 cases
        | Term.Split { slot = position; data; branches; _ } ->
            let mask = slot slots (List.length slots - 1 - position) in
            (* Opening an eta record exposes its fields. A split with no
               live branches refutes the argument and counts as a use. *)
            if
              (not (Term.eta_record st data))
              || Iarray.for_all Option.is_none branches
            then mark mask;
            Iarray.exists
              (function
                | None -> false
                | Some (count, subtree) ->
                    walk (List.init count (fun _ -> mask) @ slots) bound subtree)
              branches
      in
      ignore (walk [] 0 tree);
      (* Without a reachable clause there is nothing to compare. *)
      let arity =
        if !patterns = max_int then 0 else min !patterns max_polarity_arguments
      in
      (* Field clauses can bind extra path coordinates after the shared
         telescope. Check their full result type at the shared arity. *)
      let arity =
        match calls with Fields p -> min p.arity arity | _ -> arity
      in
      if arity = 0 then 0
      else
        let unused = lnot !used land ((1 lsl arity) - 1) in
        if unused = 0 then 0
        else
          (* A slot records which original arguments its variable depends
             on. Crossing an alias maps its parameters to these masks, so
             no substitution or normalization under binders is needed. *)
          let dependencies slots term =
            let rec collect index mask = function
              | [] -> mask
              | bits :: rest ->
                  let mask =
                    if bits land lnot mask <> 0 && Term.free_in index term then
                      mask lor bits
                    else mask
                  in
                  collect (index + 1) mask rest
            in
            (* A dependent second field can mention the first field in
               its type. Use the same approximation as in the clauses. *)
            match calls with
            | Fields _ -> mentions slots 0 0 term
            | _ -> collect 0 0 slots
          in
          (* Upstream [dependentPolarity]: an argument that the type of a
             later used argument or the result mentions is used. A blocked
             telescope conservatively requires every argument. *)
          let rec telescope position slots type_ =
            if position = arity then !used lor dependencies slots type_
            else
              match type_ with
              | Term.Pi (_, domain, body) ->
                  let bit = 1 lsl position in
                  let needed =
                    telescope (position + 1) ((bit land unused) :: slots) body
                  in
                  if needed land bit = 0 then needed
                  else needed lor dependencies slots domain
              | _ -> (
                  match Term.spine_view [] type_ with
                  | Term.Def id, arguments -> unfold position slots id arguments
                  | _ -> -1)
          and unfold position slots id arguments =
            let alias = Term.global st id in
            match alias.Term.definition with
            | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
              when not alias.sealed -> (
                Term.tick st;
                match alias_body 0 tree with
                | Some (count, body) ->
                    let count, body = alias_parameters count body in
                    if
                      count > max_polarity_arguments
                      || count <> List.length arguments
                    then -1
                    else (
                      Term.charge st count;
                      Term.enter st;
                      let parameters =
                        List.rev_map (dependencies slots) arguments
                      in
                      let needed =
                        telescope position parameters
                          (instantiate_solved st count body)
                      in
                      st.Term.depth <- st.depth - 1;
                      needed)
                | None -> -1)
            | _ -> -1
          in
          let type_ = instantiate_solved st 0 (Term.global st id).Term.type_ in
          unused land lnot (telescope 0 [] type_)
  | _ -> 0

(* All installed fields receive the same prefix. Each round removes
   slots observed in a body or its dependent type. Only a stable mask
   justifies skipping arguments forwarded between the helpers. *)
and shared_fields ~check_owner st owner arity fields =
  let rec close fuel unused =
    if fuel = 0 || unused = 0 then 0
    else
      let calls = Fields { owner; fields; unused; arity } in
      (* A lazy owner's result can also observe a forwarded parameter.
         Refine with its telescope before publishing a fixed point. *)
      let initial =
        if check_owner then unused land compute_nonvariant ~calls st owner
        else unused
      in
      let next =
        Iarray.fold_left
          (fun mask field ->
            if mask = 0 then 0 else mask land compute_nonvariant ~calls st field)
          initial fields
      in
      if next = unused then next else close (fuel - 1) next
  in
  close 4 ((1 lsl arity) - 1)

let nonvariant_slots = 64

(* A shared parameter is unused only if neither field observes it.
   Keep later arguments local to the selected field. Inspect one sibling
   directly so the two helpers never ask each other for a joint mask. *)
let field_nonvariant st id =
  let mask = compute_nonvariant ~calls:Inspect st id in
  let field = Term.global st id in
  match (field.Term.call_plan, field.definition) with
  | ( Term.Pair_member member,
      Term.Function { Term.tree = Some tree; Term.builtin = None; _ } )
    when tree == member.source && not field.sealed -> (
      let owner = Term.global st member.owner in
      match (owner.Term.call_plan, owner.definition) with
      | ( Term.Pair_call pair,
          Term.Function { Term.tree = Some source; Term.builtin = None; _ } )
        when source == pair.source && (not owner.sealed)
             && (id = pair.first || id = pair.second)
             && not (Term.global st pair.record).Term.sealed -> (
          let other = if id = pair.first then pair.second else pair.first in
          let shared = (1 lsl min max_polarity_arguments pair.arity) - 1 in
          match Term.global st other with
          | {
           Term.sealed = false;
           Term.definition =
             Term.Function { Term.tree = Some body; Term.builtin = None; _ };
           _;
          }
            when body == member.sibling ->
              let ordinary =
                if mask land shared = 0 then mask
                else
                  mask
                  land (lnot shared
                       lor compute_nonvariant ~calls:Inspect st other)
              in
              if
                ordinary land shared = shared
                || Term.rewrite_rules_for st id <> []
                || Term.rewrite_rules_for st other <> []
                || Term.rewrite_rules_for st member.owner <> []
              then ordinary
              else
                ordinary
                lor shared_fields ~check_owner:false st member.owner pair.arity
                      [: id; other :]
          | _ -> mask)
      | _ -> mask)
  | _ -> mask

(* A conversion fixes visible definitions, their types and aliases.
   Reuse only at the entry solutions. Alias recursion has different
   semantics and never consults or populates these slots. *)
let nonvariant_arguments st id =
  let cache = st.Term.scope in
  match Term.global st id with
  | {
   Term.sealed = false;
   Term.definition =
     Term.Function { Term.tree = Some tree; Term.builtin = None; _ };
   _;
  }
    when Eval.can_reuse_opening st -> (
      let slot = id land (nonvariant_slots - 1) in
      match
        if Array.length cache.Term.nonvariant = 0 then None
        else cache.nonvariant.(slot)
      with
      | Some (head, source, mask) when head = id && source == tree ->
          Term.tick st;
          mask
      | _ ->
          let before = st.fuel in
          let mask = field_nonvariant st id in
          (* A hit costs one step. Skip cheaper or incomplete analyses. *)
          if before - st.fuel > 1 then (
            if Array.length cache.nonvariant = 0 then
              cache.nonvariant <- Array.make nonvariant_slots None;
            cache.nonvariant.(slot) <- Some (id, tree, mask));
          mask)
  | _ -> field_nonvariant st id

(* A sealed function waits for clauses it is not shown here, which no
   equation can supply: its applications are stuck for good. *)
let[@inline] settled st blocker =
  if
    Term.is_undefined blocker
    && (Term.global st (Term.undefined_function blocker)).Term.sealed
  then Term.rigid
  else blocker

(* A frozen metavariable stands for a generalized variable, which upstream
   substitutes before retrying the equations that wait on it. Two calls
   stuck on it are then stuck on the same variable, so their arguments can
   be compared. Only that comparison treats it as fixed: agx may still meet
   the metavariable itself, and nothing else may fail on it. The same
   spine test applies to a missing clause both before and during
   inversion, when the opposite call waits for a metavariable. *)
let[@inline] fixed_for_spine st blocker =
  Term.is_undefined blocker || blocker = Term.rigid
  || (blocker >= 0 && st.Term.metas.(blocker).Term.frozen)

(* A split on a datatype with no constructors cannot select a body,
   even if the scrutinee is solved later. Only follow a bounded prefix
   of binders. Other trees keep the ordinary blocked-call rules. *)
let empty_eliminator st id =
  let rec empty fuel = function
    | Term.Bind rest when fuel > 0 -> empty (fuel - 1) rest
    | Term.Split { data; branches; _ } when Iarray.length branches = 0 ->
        let info = Term.datatype_info st data in
        info.defined && Array.length info.constructors = 0
    | _ -> false
  in
  id >= 0
  && (not (Term.rewrite_uninvertible st id))
  &&
  match Term.global st id with
  | {
   Term.sealed = false;
   definition =
     Term.Function { tree = Some tree; builtin = None; constant = None };
   _;
  } ->
      empty 32 tree
  | _ -> false

(* A neutral argument can contain an index that occurs in a partially
   applied map but vanishes when we compare its images at a fresh point.
   Inspect only a visible clause with one binder left and no split. *)
let pruning_image st level meta value =
  let rec one_argument tree args =
    Term.tick st;
    match (tree, args) with
    | Term.Bind (Term.Body _), [] -> true
    | Term.Bind tree, Term.EApp _ :: rest -> one_argument tree rest
    | _ -> false
  in
  let visible_map id args =
    match Term.global st id with
    | {
     sealed = false;
     definition = Term.Function { tree = Some tree; builtin = None; _ };
     _;
    } ->
        one_argument tree args
    | _ -> false
  in
  match value with
  | Term.VDef (id, args)
    when id >= 0
         && (not (Term.meta_solved st meta))
         && (not st.Term.metas.(meta).frozen)
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && visible_map id args -> (
      let point = Term.VRigid (level, []) in
      match Eval.force st (Eval.apply st value point) with
      | Term.VBlocked (_, _, blocker) as image when blocker = Term.rigid ->
          Some (point, image)
      | _ -> None)
  | _ -> None
