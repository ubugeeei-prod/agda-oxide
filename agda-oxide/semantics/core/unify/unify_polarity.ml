(* Which arguments a definition never uses, read from its clauses and
   its type. *)
let max_polarity_arguments = Sys.int_size - 1

let rec application_head = function
  | Term.App (fn, _) -> application_head fn
  | head -> head

let read_solution = Unify_bodies.read_solution

(* [term] under [size] variables, with each solved metavariable replaced by
   its solution. Every prefix of a call has the same head, so inspect it
   once. Only arguments and other subterms can introduce new heads. *)
let rec instantiate_solved st size term =
  match application_head term with
  | Term.Meta meta when Term.meta_solved st meta ->
      read_solution ~polarity:false st size term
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

(* The parameters of one definition that its clauses use. [patterns] is
   the arity of the shortest clause so far. *)
type analysis = {
  owner : int;
  calls : calls;
  mutable used : int;
  mutable patterns : int;
  (* A solved argument can call the same lifted helper many times
     with different arguments. Its parameter mask is fixed during
     this walk. Reapply it to the actual arguments at each site. *)
  mutable helpers : (int * calls * int) option array;
  (* A solved argument can share the same application throughout a
     proof. Collect its uses from an empty mask before combining them
     with the caller's uses. Both the binders and the clause slots
     determine which parameters a variable denotes. *)
  mutable recent : (int list * int * Term.term * int) or_null array;
  mutable unshared : int;
  (* Applications in a large solution often have identical shallow
     hashes. Keep a few recent candidates per bucket once the walk
     has already paid for a large read. Only exact identities hit. *)
  widen_at : int;
}

let analysis st ~calls owner =
  {
    owner;
    calls;
    used = 0;
    patterns = max_int;
    helpers = [||];
    recent = [||];
    unshared = 1024;
    widen_at = st.Term.fuel - 65536;
  }

let mark walk mask = walk.used <- walk.used lor mask
let bound_arity walk bound = walk.patterns <- min walk.patterns bound
let first_slots arity = (1 lsl arity) - 1

let slot_bit position =
  if position < max_polarity_arguments then 1 lsl position else 0

(* Every argument counts for a slot the tree does not bind. *)
let slot slots index =
  match List.nth_opt slots index with Some mask -> mask | None -> -1

let narrow_table = 1024
let wide_table = 4096
let wide_bucket = 8

let rec recent_read table slots depth term index limit =
  if index = limit then Null
  else
    match table.(index) with
    | Null -> Null
    | This (s, d, t, _) as hit when s == slots && d = depth && term == t -> hit
    | This _ -> recent_read table slots depth term (index + 1) limit

let visible_function st id =
  Term.tick st;
  id >= 0
  &&
  match Term.global st id with
  | {
   Term.sealed = false;
   definition = Term.Function { tree = Some _; builtin = None; _ };
   _;
  } ->
      Term.rewrite_rules_for st id = []
  | _ -> false

let rec binds_only_fields = function
  | Term.Bind rest -> binds_only_fields rest
  | Term.Copattern _ -> true
  | _ -> false

(* Whether a tactic gave the metavariable at the head the name of a proof. *)
let rec solves_proof st = function
  | Term.App (fn, _) -> solves_proof st fn
  | Term.Meta meta -> st.Term.metas.(meta).syntax = Term.Named_proof
  | _ -> false

(* [Agda.TypeChecking.Polarity.computePolarity]: a nonvariant slot
   is unused by every clause, later used domain and the result type.
   For eta matches and computed values, only observed fields or terms
   contribute. Slots beyond a clause's patterns are used. *)
let rec compute_nonvariant ~calls st id =
  match (Term.global st id).Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = None; _ } ->
      let walk = analysis st ~calls id in
      ignore (clauses st walk tree [] 0 tree);
      (* Without a reachable clause there is nothing to compare. *)
      let arity =
        if walk.patterns = max_int then 0
        else min walk.patterns max_polarity_arguments
      in
      (* Field clauses can bind extra path coordinates after the shared
         telescope. Check their full result type at the shared arity. *)
      let arity =
        match calls with Fields shared -> min shared.arity arity | _ -> arity
      in
      let unused = lnot walk.used land first_slots arity in
      if unused = 0 then 0
      else
        let type_ = instantiate_solved st 0 (Term.global st id).Term.type_ in
        unused land lnot (telescope st walk ~arity ~unused 0 [] type_)
  | _ -> 0

(* Add the uses of each clause. A reachable clause bounds the arity from
   above. Later clauses can only lower that bound and add uses. Once every
   bit in the remaining prefix is used, no sibling can make one nonvariant,
   and the walk returns [true]. *)
and clauses st walk root slots bound = function
  | Term.Body body ->
      Term.tick st;
      mark walk (mentions st walk slots 0 0 body);
      bound_arity walk bound;
      let arity = min walk.patterns max_polarity_arguments in
      lnot walk.used land first_slots arity = 0
  | Term.Bind rest ->
      clauses st walk root (slot_bit bound :: slots) (bound + 1) rest
  | Term.Bound (term, rest) ->
      let mask = mentions st walk slots 0 0 term in
      clauses st walk root (mask :: slots) bound rest
  | Term.Unreachable -> false
  | Term.Copattern { record; fields } ->
      let unused = unused_by_fields st walk root bound ~record fields in
      mark walk (lnot unused);
      bound_arity walk bound;
      true
  | Term.Split_literal { slot = position; cases; fallback } ->
      mark walk (slot slots (List.length slots - 1 - position));
      clauses st walk root slots bound fallback
      || Iarray.exists
           (fun (_, subtree) -> clauses st walk root slots bound subtree)
           cases
  | Term.Split { slot = position; data; branches; _ } ->
      let mask = slot slots (List.length slots - 1 - position) in
      (* Opening an eta record exposes its fields. A split with no
         live branches refutes the argument and counts as a use. *)
      if
        (not (Term.eta_record st data))
        || Iarray.for_all Option.is_none branches
      then mark walk mask;
      Iarray.exists
        (function
          | None -> false
          | Some (count, subtree) ->
              let fields = List.init count (fun _ -> mask) in
              clauses st walk root (fields @ slots) bound subtree)
        branches

(* The slots that no field of a copattern definition observes. *)
and unused_by_fields st walk root bound ~record fields =
  let id = walk.owner in
  match walk.calls with
  | Inspect
    when bound > 0
         && bound <= max_polarity_arguments
         && Iarray.length fields > 0
         && Iarray.length fields <= 16
         && binds_only_fields root && visible_function st id
         && (not (Term.global st record).sealed)
         && Iarray.for_all (visible_function st) fields ->
      completed_fields st id root fields (fun () ->
          shared_fields ~check_owner:true st id bound fields)
  | Fields shared when id = shared.owner && fields == shared.fields ->
      shared.unused
  | _ -> 0

(* [mask] with the slots that [term] uses under [depth] binders. *)
and mentions st walk slots depth mask term =
  match term with
  | Term.App _
    when walk.unshared = 0
         && st.Term.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      if Array.length walk.recent <= narrow_table && st.fuel <= walk.widen_at
      then walk.recent <- Array.make (wide_table * wide_bucket) Null
      else if Array.length walk.recent = 0 then
        walk.recent <- Array.make narrow_table Null;
      let table = walk.recent in
      let width =
        if Array.length table = narrow_table then 1 else wide_bucket
      in
      let hash = Hashtbl.hash_param 32 48 term lxor depth in
      let start = hash * width land (Array.length table - 1) in
      match recent_read table slots depth term start (start + width) with
      | This (_, _, _, found) ->
          Term.tick st;
          mask lor found
      | Null ->
          let found = inspect st walk slots depth 0 term in
          if width > 1 then Array.blit table start table (start + 1) (width - 1);
          table.(start) <- This (slots, depth, term, found);
          mask lor found)
  | Term.App _ when walk.unshared > 0 ->
      walk.unshared <- walk.unshared - 1;
      inspect st walk slots depth mask term
  | _ -> inspect st walk slots depth mask term

and inspect st walk slots depth mask = function
  | Term.Var index ->
      if index >= depth then mask lor slot slots (index - depth) else mask
  | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      mask
  | Term.Meta meta as term ->
      if Term.meta_solved st meta then solved st walk slots depth mask term
      else mask
  | Term.Lam (_, body) -> mentions st walk slots (depth + 1) mask body
  | Term.Pi (binder, domain, body) ->
      let mask =
        match walk.calls with
        | Fields _ ->
            let found = ref mask in
            ignore
              (Term.binder_uses
                 (fun term ->
                   found := mentions st walk slots depth !found term;
                   false)
                 binder);
            !found
        | _ -> mask
      in
      let mask = mentions st walk slots depth mask domain in
      mentions st walk slots (depth + 1) mask body
  | Term.App _ as call -> application st walk slots depth mask call
  | Term.Proj (term, _, _)
  | Term.Sort (Term.Universe term | Term.Proposition term | Term.Strict term) ->
      mentions st walk slots depth mask term

and application st walk slots depth mask call =
  match (application_head call, walk.calls) with
  | Term.Def callee, Fields shared
    when callee = shared.owner || Iarray.exists (Int.equal callee) shared.fields
    ->
      let arguments = snd (Term.spine_view [] call) in
      if List.compare_length_with arguments shared.arity >= 0 then
        forwarded st walk slots depth mask shared.unused arguments
      else mentions_spine st walk slots depth mask call
  | Term.Def callee, calls when callee = walk.owner || returns_to calls callee
    ->
      let arguments = snd (Term.spine_view [] call) in
      recursive st walk slots depth mask 0 (-1) arguments
  | Term.Def callee, Inspect when callee >= 0 -> (
      match forwarding st callee call with
      | Alias arguments ->
          let unused = helper st walk Stop callee in
          forwarded st walk slots depth mask unused arguments
      | Branch arguments
        when (not (Term.global st walk.owner).Term.sealed)
             && Term.rewrite_rules_for st walk.owner = [] ->
          let unused = helper st walk (Return_to walk.owner) callee in
          recursive st walk slots depth mask 0 unused arguments
      | Branch _ | Other -> passed_to st walk slots depth mask callee call)
  | Term.Def callee, _ -> passed_to st walk slots depth mask callee call
  | Term.Meta meta, _ when Term.meta_solved st meta ->
      solved st walk slots depth mask call
  | _ -> mentions_spine st walk slots depth mask call

(* A datatype can ignore a parameter. Ask only when its arguments would
   otherwise add a use. *)
and passed_to st walk slots depth mask callee call =
  let found = mentions_spine st walk slots depth mask call in
  if found = mask then mask
  else
    match Unify_family_parameters.unused st callee with
    | 0 -> found
    | unused ->
        let arguments = snd (Term.spine_view [] call) in
        forwarded st walk slots depth mask unused arguments

(* The nonvariant slots of a lifted helper, kept for the whole walk. *)
and helper st walk calls callee =
  if st.Term.operand_capture <> None || Eval.rewriting_active st then
    compute_nonvariant ~calls st callee
  else
    let slot = callee land 63 in
    match
      if Array.length walk.helpers = 0 then None else walk.helpers.(slot)
    with
    | Some (head, kind, mask) when head = callee && kind = calls ->
        Term.tick st;
        mask
    | _ ->
        let before = st.fuel in
        let mask = compute_nonvariant ~calls st callee in
        if before - st.fuel > 8 then (
          if Array.length walk.helpers = 0 then
            walk.helpers <- Array.make 64 None;
          walk.helpers.(slot) <- Some (callee, calls, mask));
        mask

(* A clause keeps the metavariables solved after it was checked, and
   each is applied to every variable in scope. Upstream instantiates
   them before it computes polarity, so their solutions count. *)
and solved st walk slots depth mask term =
  if
    mask <> 0 && depth = 0
    && st.Term.operand_capture = None
    && (not (Eval.rewriting_active st))
    && Unify_bodies.covered_solution st slots mask term
  then mask
  else
    match
      if solves_proof st term then named_proof st walk slots depth term
      else None
    with
    | Some (slots, call) -> mentions st walk slots 0 mask call
    | None ->
        mentions st walk slots depth mask
          (read_solution
             ~polarity:(mask <> 0 && depth = 0)
             st
             (List.length slots + depth)
             term)

(* The call that a tactic gave a metavariable by its name, with the slots
   that each of its variables stands for. Upstream inspects this call, and
   computing it could take most of the budget. Decision 3862. *)
and named_proof st walk slots depth term =
  match Term.spine_view [] term with
  | Term.Meta meta, arguments -> (
      let rec apply inner body = function
        | [] -> Some (inner, body)
        | argument :: rest -> (
            match body with
            | Term.Lam (_, body) ->
                let used = mentions st walk slots depth 0 argument in
                apply (used :: inner) body rest
            | _ -> None)
      in
      match (st.Term.metas.(meta).solution, arguments) with
      | Some (Term.VLam (binder, { env = []; body })), _ :: _ ->
          apply [] (Term.Lam (binder, body)) arguments
      | _ -> None)
  | _ -> None

(* Skip the arguments whose bit in [unused] is set. *)
and forwarded st walk slots depth mask unused = function
  | [] -> mask
  | argument :: rest ->
      let mask =
        if unused land 1 = 0 then mentions st walk slots depth mask argument
        else mask
      in
      forwarded st walk slots depth mask (unused lsr 1) rest

and mentions_spine st walk slots depth mask = function
  | Term.App (fn, argument) -> (
      match walk.calls with
      (* The final operand of an application often supplies the
         parameters of the solved implicit arguments before it. *)
      | Stop when st.Term.operand_capture = None ->
          let mask = mentions st walk slots depth mask argument in
          mentions_spine st walk slots depth mask fn
      | _ ->
          let mask = mentions_spine st walk slots depth mask fn in
          mentions st walk slots depth mask argument)
  | head -> mentions st walk slots depth mask head

(* A recursive call that passes an argument on in its own position does
   not use it. Upstream's occurrence graph reaches the same fixpoint:
   the edge from the argument back to itself adds no occurrence.
   Across a branch helper, both edges must preserve the position.
   A permutation could feed a different, observed parameter. *)
and recursive st walk slots depth mask position unused = function
  | [] -> mask
  | argument :: rest ->
      let own =
        match argument with
        | Term.Var index ->
            index >= depth
            && position < max_polarity_arguments
            && unused land (1 lsl position) <> 0
            && slot slots (index - depth) = 1 lsl position
        | _ -> false
      in
      let mask =
        if own then mask else mentions st walk slots depth mask argument
      in
      recursive st walk slots depth mask (position + 1) unused rest

(* A slot records which original arguments its variable depends
   on. Crossing an alias maps its parameters to these masks, so
   no substitution or normalization under binders is needed. *)
and dependencies st walk slots term =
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
  match walk.calls with
  | Fields _ -> mentions st walk slots 0 0 term
  | _ -> collect 0 0 slots

(* Upstream [dependentPolarity]: an argument that the type of a
   later used argument or the result mentions is used. A blocked
   telescope conservatively requires every argument. *)
and telescope st walk ~arity ~unused position slots type_ =
  if position = arity then walk.used lor dependencies st walk slots type_
  else
    match type_ with
    | Term.Pi (_, domain, body) ->
        let bit = 1 lsl position in
        let needed =
          telescope st walk ~arity ~unused (position + 1)
            ((bit land unused) :: slots)
            body
        in
        if needed land bit = 0 then needed
        else needed lor dependencies st walk slots domain
    | _ -> (
        match Term.spine_view [] type_ with
        | Term.Def id, arguments ->
            unfold st walk ~arity ~unused position slots id arguments
        | _ -> -1)

and unfold st walk ~arity ~unused position slots id arguments =
  match Term.global st id with
  | {
   Term.sealed = false;
   definition = Term.Function { tree = Some tree; builtin = None; _ };
   _;
  } -> (
      Term.tick st;
      match alias_body 0 tree with
      | Some (count, body) ->
          let count, body = alias_parameters count body in
          if count > max_polarity_arguments || count <> List.length arguments
          then -1
          else (
            Term.charge st count;
            Term.enter st;
            let parameters =
              List.rev_map (dependencies st walk slots) arguments
            in
            let needed =
              telescope st walk ~arity ~unused position parameters
                (instantiate_solved st count body)
            in
            st.Term.depth <- st.depth - 1;
            needed)
      | None -> -1)
  | _ -> -1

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
  close 4 (first_slots arity)
