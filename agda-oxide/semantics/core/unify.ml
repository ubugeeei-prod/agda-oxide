let set_solution st meta value =
  let cell = st.Term.metas.(meta) in
  (match st.solution_trail with
  | None -> ()
  | Some trail -> st.solution_trail <- Some ((meta, cell.Term.solution) :: trail));
  cell.solution <- Some value;
  st.solved <- st.solved + 1

let rec contains st variable (heads @ local) =
  match heads with
  | [] -> false
  | head :: rest ->
      Term.tick st;
      head = variable || contains st variable rest

type argument_heads =
  | Variables of int * int list * bool
  | Rigidly_blocked_argument
  | Unsupported_argument

(* Prepending the heads puts the outermost argument first. *)
let rec argument_heads st (heads @ local) arity pattern spine @ local =
  match spine with
  | [] -> exclave_ Variables (arity, heads, pattern)
  | Term.EApp argument :: rest -> (
      let argument = Eval.force_operand st argument in
      Term.tick st;
      match Eval.force st argument with
      | Term.VRigid (variable, eliminations) ->
          let pattern =
            pattern && eliminations = [] && not (contains st variable heads)
          in
          exclave_
          argument_heads st (variable :: heads) (arity + 1) pattern rest
      | Term.VBlocked (_, _, blocker) when blocker = Term.rigid ->
          Rigidly_blocked_argument
      | _ -> Unsupported_argument)
  | Term.EProj _ :: _ -> Unsupported_argument

(* One binder for every lambda of a solution: solutions are retained. *)
let solution_binder = Term.explicit "x"
let max_polarity_arguments = Sys.int_size - 1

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

(* A lifted let is applied to its entire context. Follow one plain
   alias only when every parameter has a corresponding argument. *)
let alias_arguments st callee call =
  let rec collect count arguments tree call =
    Term.tick st;
    match (tree, call) with
    | Term.Bind rest, Term.App (fn, argument)
      when count < max_polarity_arguments ->
        collect (count + 1) (argument :: arguments) rest fn
    | Term.Body _, Term.Def _ -> Some arguments
    | _ -> None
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
  | _ -> None

(* The arguments of a function that no clause matches on or mentions, as a
   bit set over the first [max_polarity_arguments] positions. Upstream calls
   them [Nonvariant] ([Agda.TypeChecking.Polarity.computePolarity]): their
   occurrences are [Unused], and no later used argument nor the result type
   depends on them. Matching on an eta record is not a proper match there;
   only uses of its fields count. A value computed from arguments uses them
   when it is used. Arguments beyond a clause's patterns are used. *)
let rec compute_nonvariant ~aliases st id =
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
        | Term.Pi (_, domain, body) ->
            mentions slots (depth + 1) (mentions slots depth mask domain) body
        | Term.App _ as call -> (
            (* Only recursion and saturated aliases need argument positions. *)
            match application_head call with
            | Term.Def callee when callee = id ->
                recursive slots depth mask 0 (snd (Term.spine_view [] call))
            | Term.Def callee when aliases && callee >= 0 -> (
                match alias_arguments st callee call with
                | Some arguments ->
                    let unused = compute_nonvariant ~aliases:false st callee in
                    forwarded slots depth mask unused arguments
                | None -> mentions_spine slots depth mask call)
            | Term.Meta meta when Term.meta_solved st meta ->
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
      and recursive slots depth mask position = function
        | [] -> mask
        | (Term.Var index as argument) :: rest ->
            let own =
              index >= depth
              && position < max_polarity_arguments
              && slot slots (index - depth) = 1 lsl position
            in
            let mask =
              if own then mask else mentions slots depth mask argument
            in
            recursive slots depth mask (position + 1) rest
        | argument :: rest ->
            recursive slots depth
              (mentions slots depth mask argument)
              (position + 1) rest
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
        | Term.Copattern _ ->
            (* The field functions take the same arguments. *)
            mark (-1);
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
            collect 0 0 slots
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

let nonvariant_slots = 64

(* A shared parameter is unused only if neither field observes it.
   Keep later arguments local to the selected field. Inspect one sibling
   directly so the two helpers never ask each other for a joint mask. *)
let field_nonvariant st id =
  let mask = compute_nonvariant ~aliases:true st id in
  let field = Term.global st id in
  match (field.Term.call_plan, field.definition) with
  | ( Term.Pair_member member,
      Term.Function { Term.tree = Some tree; Term.builtin = None; _ } )
    when mask <> 0 && tree == member.source && not field.sealed -> (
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
            when body == member.sibling && mask land shared <> 0 ->
              mask
              land (lnot shared lor compute_nonvariant ~aliases:true st other)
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

(* Upstream [Agda.TypeChecking.Injectivity]. A clause's result head, and the
   clauses of a function grouped by it, let an equation [f us = v] with [f us]
   blocked on a metavariable pick the only clause that can produce the head of
   [v]. *)
type head =
  | Head_constant of int
  | Head_argument of int
  | Head_rigid of int
  | Head_pi
  | Head_sort
  | Head_unknown

(* A clause pattern. Each variable has its own number. A dot pattern is a
   term over the variables of the clause at the split that forced it. *)
type pattern =
  | Any of int
  | Constructor of int * pattern list
  | Literal of Term.literal
  | Dot of Term.term * bound list

and bound = Pattern of pattern | Let of Term.term * bound list | Unused

type clause = {
  patterns : pattern list;
  variables : int;
  result : head;
  arity : int;
}

type pattern_cell =
  | Hole
  | Matched of int * pattern_cell ref list
  | Matched_literal of Term.literal
  | Forced of Term.term * slot list

and slot =
  | Argument of int * pattern_cell ref
  | Field of pattern_cell ref
  | Computed of Term.term * slot list

exception Not_injective

(* Whether [term], under [slots], refers to [cell], directly or through a
   dot pattern or a constructor pattern. Index refinements are built from
   variables, constructors, literals, and applications; anything else
   counts as a reference. *)
let rec mentions_cell cell slots = function
  | Term.Var index -> (
      match List.nth_opt slots index with
      | Some (Argument (_, other) | Field other) -> reaches cell other
      | Some (Computed (term, slots)) -> mentions_cell cell slots term
      | None -> false)
  | Term.App (fn, argument) ->
      mentions_cell cell slots fn || mentions_cell cell slots argument
  | Term.Con _ | Term.Def _ | Term.Lit _ -> false
  | _ -> true

and reaches cell other =
  other == cell
  ||
  match !other with
  | Forced (term, slots) -> mentions_cell cell slots term
  | Matched (_, fields) -> List.exists (reaches cell) fields
  | Hole | Matched_literal _ -> false

(* Freeze the cells of one clause. A cell met twice, as an argument and as
   a slot of a dot pattern, keeps its variable number. *)
let freeze_clause arguments =
  let numbers = ref [] and count = ref 0 in
  let forcing = ref [] and dots = ref [] in
  let rec freeze cell =
    match !cell with
    | Hole -> (
        match List.assq_opt cell !numbers with
        | Some number -> Any number
        | None ->
            let number = !count in
            incr count;
            numbers := (cell, number) :: !numbers;
            Any number)
    | Matched (constructor, fields) ->
        Constructor (constructor, List.map freeze fields)
    | Matched_literal literal -> Literal literal
    | Forced (term, slots) -> (
        match List.assq_opt cell !dots with
        | Some pattern -> pattern
        | None ->
            forcing := cell :: !forcing;
            (* A forced term is built from variables, constructors,
               literals, and applications. Only the variables it uses are
               frozen. *)
            let rec uses index = function
              | Term.Var other -> other = index
              | Term.App (fn, argument) -> uses index fn || uses index argument
              | _ -> false
            in
            let pattern =
              Dot
                ( term,
                  List.mapi
                    (fun index slot ->
                      if uses index term then freeze_slot slot else Unused)
                    slots )
            in
            forcing := List.tl !forcing;
            dots := (cell, pattern) :: !dots;
            pattern)
  and freeze_slot = function
    | Argument (_, cell) | Field cell ->
        (* The slots of a dot pattern include the variable it forces, which
           its term does not mention. *)
        if List.memq cell !forcing then Unused else Pattern (freeze cell)
    | Computed (term, slots) -> Let (term, List.map freeze_slot slots)
  in
  let patterns = List.rev_map freeze arguments in
  (patterns, !count)

let literal_head st = function
  | (Term.Nat _ | Term.Wide_nat _) as number when st.Term.nat_zero >= 0 ->
      Head_constant
        (if Term.natural_zero number then st.nat_zero else st.nat_suc)
  | _ -> Head_unknown

(* An eta record pattern exposes fields even for a neutral argument.
   Follow a single such split only for a saturated call whose body has
   a fixed datatype head. Field aliases do not consume arguments. *)
let eta_result_head st id tree arguments =
  (* Notation such as [pair = Σ] can introduce a plain alias. Only a
     fixed datatype head survives, never a variable or another split. *)
  let datatype_head term =
    match application_head term with
    | Term.Def head when head <> Term.erased -> (
        match (Term.global st head).Term.definition with
        | Term.Datatype _ -> Head_constant head
        | _ -> Head_unknown)
    | _ -> Head_unknown
  in
  let rec walk split arity tree =
    Term.tick st;
    match tree with
    | Term.Bind rest -> walk split (arity + 1) rest
    | Term.Split { slot; data; branches; index_refinements = None }
      when (not split) && slot < arity && Term.eta_record st data
           && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (_, rest) -> walk true arity rest
        | None -> Head_unknown)
    | Term.Bound (Term.Var _, rest) when split -> walk true arity rest
    | Term.Body term when split && List.compare_length_with arguments arity = 0
      -> (
        match Term.spine_view [] term with
        | Term.Def head, args when head <> Term.erased -> (
            match Term.global st head with
            | { Term.definition = Term.Datatype _; _ } -> Head_constant head
            | {
             Term.sealed = false;
             Term.definition =
               Term.Function { Term.tree = Some alias; Term.builtin = None; _ };
             _;
            } -> (
                match alias_body 0 alias with
                | Some (count, body)
                  when List.compare_length_with args count >= 0 ->
                    datatype_head body
                | _ -> Head_unknown)
            | _ -> Head_unknown)
        | _ -> Head_unknown)
    | _ -> Head_unknown
  in
  if (Term.global st id).Term.sealed || Eval.rewriting_active st then
    Head_unknown
  else walk false 0 tree

(* Upstream [headSymbol] of a clause body, with the clause's patterns in
   place of its variables. *)
let rec cell_head st cell =
  match !cell with
  | Hole -> None
  | Matched (constructor, _) -> Some (Head_constant constructor)
  | Matched_literal literal -> Some (literal_head st literal)
  | Forced (term, slots) -> Some (body_head st slots term [])

and body_head st slots term arguments =
  Term.tick st;
  match term with
  | Term.App (fn, argument) -> body_head st slots fn (argument :: arguments)
  | Term.Var index -> (
      match (arguments, List.nth_opt slots index) with
      | _ :: _, _ | _, None -> Head_unknown
      | [], Some (Argument (position, cell)) -> (
          match cell_head st cell with
          | None -> Head_argument position
          | Some head -> head)
      | [], Some (Field cell) -> (
          (* Upstream only inverts a variable bound directly by a clause
             pattern. *)
          match cell_head st cell with
          | None -> raise Not_injective
          | Some head -> head)
      | [], Some (Computed (term, slots)) -> body_head st slots term [])
  | Term.Con constructor -> Head_constant constructor
  | Term.Lit literal -> literal_head st literal
  | Term.Def id when id = Term.erased -> Head_unknown
  | Term.Def id -> (
      match (Term.global st id).Term.definition with
      | Term.Datatype _ | Term.Axiom -> Head_constant id
      | Term.Function { Term.tree = Some tree; Term.builtin = None; _ } -> (
          match alias_body 0 tree with
          | Some (arity, body) when arity <= List.length arguments -> (
              let surplus = List.drop arity arguments in
              (* Charge forwarded arguments again on each unfolding. *)
              if surplus <> [] then Term.charge st (List.length surplus);
              let rec strip arguments = function
                | Term.App (fn, _) -> strip (arguments + 1) fn
                | head -> (head, arguments)
              in
              match strip 0 body with
              | Term.Var index, extra when index < arity -> (
                  let argument = List.nth arguments (arity - 1 - index) in
                  (* In [apply tree x = tree x], the supplied constructor
                     survives application. An arbitrary function need not. *)
                  if extra = 0 && surplus = [] then
                    body_head st slots argument []
                  else
                    match application_head argument with
                    | Term.Con constructor -> Head_constant constructor
                    | _ -> Head_unknown)
              (* A point-free alias may forward the remaining arguments
                 to another alias. Its bound variables are not clause slots. *)
              | _ -> body_head st [] body surplus)
          | None -> eta_result_head st id tree arguments
          | Some _ -> Head_unknown)
      | _ -> Head_unknown)
  | Term.Pi _ -> Head_pi
  | Term.Sort _ -> Head_sort
  | Term.Lam _ | Term.Meta _ | Term.Proj _ -> Head_unknown

(* Numeric notation applies a projected method to a literal and its
   evidence. One public alias can stand for the projection. Only the
   computed result identifies a constructor: a user instance may map
   the literal to a completely different number. *)
let numeral_projection st id =
  let projection = function
    | Term.Function
        {
          Term.builtin = None;
          Term.tree =
            Some
              (Term.Bind
                (Term.Bind
                  (Term.Bind (Term.Body (Term.Proj (Term.Var 0, _, _))))));
          _;
        } ->
        true
    | _ -> false
  in
  match (Term.global st id).Term.definition with
  | Term.Function
      { Term.builtin = None; Term.tree = Some (Term.Body (Term.Def target)); _ }
    when target <> Term.erased ->
      projection (Term.global st target).Term.definition
  | definition -> projection definition

let clause_head st slots body =
  match (body_head st slots body [], body) with
  | ( Head_unknown,
      Term.App
        ( Term.App
            ( Term.App (Term.App (Term.App (Term.Def converter, _), _), _),
              Term.Lit (Term.Nat _ | Term.Wide_nat _) ),
          _ ) )
    when converter <> Term.erased
         && st.Term.operand_capture = None
         && (not (Eval.rewriting_active st))
         && numeral_projection st converter -> (
      let env =
        List.mapi
          (fun index _ ->
            Term.tick st;
            { Term.operand_raw = Term.VRigid (index, []) })
          slots
      in
      match Eval.force st (Eval.eval st env body) with
      | Term.VLit lit -> literal_head st lit
      | _ -> Head_unknown)
  | head, _ -> head

(* Upstream [checkInjectivity]: the clauses by result head, or [None]. A
   function needs a clause with a proper match, that is on a datatype other
   than an eta record or on a literal, and at most one clause whose head is
   unknown. A clause under a split on a computed value, as with-abstraction
   makes, counts once with an unknown head. *)
let clause_inverse st id =
  match (Term.global st id).Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = _; _ } -> (
      let clauses = ref [] and proper = ref false in
      let record arguments result =
        let patterns, variables = freeze_clause arguments in
        clauses :=
          { patterns; variables; result; arity = List.length arguments }
          :: !clauses
      in
      let rec walk slots arguments matching = function
        | Term.Body body ->
            if matching then proper := true;
            record arguments (clause_head st slots body)
        | Term.Bind rest ->
            let cell = ref Hole in
            walk
              (Argument (List.length arguments, cell) :: slots)
              (cell :: arguments) matching rest
        | Term.Bound (term, rest) ->
            walk (Computed (term, slots) :: slots) arguments matching rest
        | Term.Unreachable -> ()
        | Term.Copattern _ ->
            (* Upstream gives copattern clauses no inverse head. *)
            record arguments Head_unknown
        | Term.Split_literal { slot; cases; fallback } -> (
            match List.nth_opt slots (List.length slots - 1 - slot) with
            | Some (Argument (_, cell) | Field cell) ->
                Iarray.iter
                  (fun (literal, subtree) ->
                    cell := Matched_literal literal;
                    walk slots arguments true subtree;
                    cell := Hole)
                  cases;
                walk slots arguments matching fallback
            | _ -> record arguments Head_unknown)
        | Term.Split { slot; data; branches; index_refinements } -> (
            match List.nth_opt slots (List.length slots - 1 - slot) with
            | Some (Argument (_, cell) | Field cell) ->
                let constructors =
                  (Term.datatype_info st data).Term.constructors
                in
                let matching = matching || not (Term.eta_record st data) in
                Iarray.iteri
                  (fun ordinal -> function
                    | None -> ()
                    | Some (count, subtree) ->
                        let fields = List.init count (fun _ -> ref Hole) in
                        cell := Matched (constructors.(ordinal), fields);
                        let slots =
                          List.rev_map (fun field -> Field field) fields @ slots
                        in
                        (* A variable that the indices of the constructor fix
                           is a dot pattern, as upstream's [DotP]. *)
                        let forced =
                          match index_refinements with
                          | None -> []
                          | Some refinements ->
                              List.filter_map
                                (fun (index, term) ->
                                  Term.tick st;
                                  match List.nth_opt slots index with
                                  | Some (Argument (_, cell) | Field cell)
                                    when (match !cell with
                                         | Hole -> true
                                         | _ -> false)
                                         && not (mentions_cell cell slots term)
                                    ->
                                      cell := Forced (term, slots);
                                      Some cell
                                  | _ -> None)
                                (Iarray.get refinements ordinal)
                        in
                        walk slots arguments matching subtree;
                        List.iter (fun cell -> cell := Hole) forced;
                        cell := Hole)
                  branches
            | _ -> record arguments Head_unknown)
      in
      match walk [] [] false tree with
      | exception Not_injective -> None
      | () ->
          let unknown =
            List.length
              (List.filter
                 (fun clause -> clause.result = Head_unknown)
                 !clauses)
          in
          if (not !proper) || unknown > 1 then None
          else Some (List.rev !clauses))
  | _ -> None

(* A lossy comparison must not infer the parameters Agda drops from a
   projection-like function. Mirror [makeProjection] on the checked tree:
   a principal argument [D x₁ ... xₙ] determines the preceding parameters,
   and only that argument can be matched, once. *)
let projection_position st id =
  let rec principal count index = function
    | Term.App (fn, Term.Var i) when i = index && index < count ->
        Term.tick st;
        principal count (index + 1) fn
    | Term.Def head when index = count && head >= 0 -> (
        match (Term.global st head).Term.definition with
        | Term.Datatype _ | Term.Axiom -> true
        | _ -> false)
    | _ -> false
  in
  let rec independent count depth term =
    Term.tick st;
    match term with
    | Term.Var index -> index < depth - count || index >= depth
    | Term.Def head -> head <> id
    | Term.App (fn, arg) ->
        independent count depth fn && independent count depth arg
    | Term.Proj (record, _, _) -> independent count depth record
    | Term.Lam (_, body) -> independent count (depth + 1) body
    | Term.Pi (_, domain, body) ->
        independent count depth domain && independent count (depth + 1) body
    | Term.Sort (Term.Universe l | Term.Strict l | Term.Proposition l) ->
        independent count depth l
    | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> true
  in
  let rec shallow count depth matched tree =
    Term.tick st;
    match tree with
    | Term.Bind rest -> shallow count (depth + 1) matched rest
    | Term.Bound (value, rest) ->
        independent count depth value && shallow count (depth + 1) matched rest
    | Term.Split { slot; branches; _ } when (not matched) && slot = count ->
        Iarray.for_all
          (function
            | None -> true
            | Some (fields, branch) ->
                shallow count (depth + fields) true branch)
          branches
    | Term.Split_literal { slot; cases; fallback }
      when (not matched) && slot = count ->
        shallow count depth true fallback
        && Iarray.for_all
             (fun (_, branch) -> shallow count depth true branch)
             cases
    | Term.Body term -> depth >= count && independent count depth term
    | Term.Split _ | Term.Split_literal _ | Term.Copattern _ | Term.Unreachable
      ->
        false
  in
  (* As in Agda, prefer the last eligible principal argument. *)
  let rec candidate tree count found = function
    | Term.Pi (_, domain, body) ->
        Term.tick st;
        let found =
          if count > 0 && principal count 0 domain && shallow count 0 false tree
          then Some count
          else found
        in
        candidate tree (count + 1) found body
    | _ -> found
  in
  match Term.global st id with
  | { Term.projection_status = Term.Projection_at position; _ } -> Some position
  | {
   Term.projection_status = Term.Projection_candidate;
   Term.sealed = false;
   Term.definition = Term.Function { Term.tree = Some tree; _ };
   Term.type_;
   _;
  } -> (
      match candidate tree 0 None type_ with
      | Some _ as position when Option.is_none (clause_inverse st id) ->
          position
      | _ -> None)
  | _ -> None

let may_be_projection_like st id = Option.is_some (projection_position st id)

(* Roll back assignments, new metavariables, and delayed constraints unless
   a caller commits a successful run. [run] raises [Mismatch] for a definite
   failure. The work spent stays in the step budget. *)
type trial = Fits | Different | Waits

let trial ~commit st run =
  (* A trial may run inside another; what an inner trial commits is undone
     with the outer one. *)
  let outer = st.Term.solution_trail in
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
  st.solution_trail <- Some [];
  match run () with
  | () when st.postponed == postponed ->
      if commit then
        match outer with
        | None -> st.solution_trail <- None
        | Some earlier ->
            st.solution_trail <- Some (Option.get st.solution_trail @ earlier)
      else rollback ();
      Fits
  | () ->
      rollback ();
      Waits
  | exception Term.Mismatch ->
      rollback ();
      Different
  | exception error ->
      rollback ();
      raise error

let applied_type st entry spine =
  let consume type_ = function
    | Term.EApp argument -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, closure) -> Eval.instantiate st closure argument
        | Term.VDef (id, [ _; _; Term.EApp family; _ ])
          when id = st.Term.faces.path ->
            let family = Eval.force_operand st family in
            Eval.apply st family argument
        | _ -> raise Term.Mismatch)
    | Term.EProj _ -> raise Term.Mismatch
  in
  Eval.force st (List.fold_left consume entry.Term.type_value (List.rev spine))

(* Projected paths compute only the requested field to allow a field to
   use its siblings. During whole-record conversion expose the constructor
   again, but only for fully applied definitions of records with eta. *)
let force_record st value =
  match Eval.force st value with
  | Term.VBlocked (id, spine, blocker) as value
    when blocker = Term.rigid && st.Term.faces.path >= 0 -> (
      let rec expose tree = function
        | Term.EApp _ :: rest -> (
            match tree with Term.Bind tree -> expose tree rest | _ -> value)
        | [] -> (
            match tree with
            | Term.Copattern { record; fields } when Term.eta_record st record
              ->
                let info = Term.datatype_info st record in
                let arguments = Eval.arguments_of st spine in
                let values = ref [] in
                Iarray.iter
                  (fun field ->
                    Term.tick st;
                    let v =
                      if field = Term.erased then Term.VDef (Term.erased, [])
                      else Eval.apply_global st field arguments
                    in
                    values := { Term.operand_raw = v } :: !values)
                  fields;
                Term.VCon (info.Term.constructors.(0), !values)
            | Term.Copattern _
              when st.operand_capture = None && not (Eval.rewriting_active st)
              -> (
                (* Substitution in a generic copattern call may turn its
                   last argument into an endpoint after path application
                   has consumed the eliminator. Recover the declared
                   boundary, never eta-expand a record without eta. *)
                match Eval.observed_spine st spine with
                | Term.EApp { Term.operand_raw = Term.VDef (i, []) } :: prefix
                  when i >= 0
                       && (i = st.faces.endpoints.zero
                          || i = st.faces.endpoints.one) -> (
                    match applied_type st (Term.global st id) prefix with
                    | Term.VDef (p, [ Term.EApp r; Term.EApp l; _; _ ])
                      when p = st.faces.path ->
                        let r = Eval.force_operand st r in
                        let l = Eval.force_operand st l in
                        Eval.force st
                          (if i = st.faces.endpoints.zero then l else r)
                    | _ -> value
                    | exception Term.Mismatch -> value)
                | _ -> value)
            | _ -> value)
        | Term.EProj _ :: _ -> value
      in
      match (Term.global st id).Term.definition with
      | Term.Function { Term.tree = Some tree; _ } -> expose tree spine
      | _ -> value)
  | value -> value

(* Suspended prefixes end in rigid variables. Different prefix lengths
   leave a successor against a variable, and a literal cannot have that
   variable as its tail. Equal lengths still require comparing the tails
   at the caller's type, including their spines. *)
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

(* In a long conjunction, looking up every level in the original
   association list would scan the same assignments quadratically.
   Keep the first assignment, just like [List.assoc_opt]. *)
let face_environment names level map =
  if level >= 0 && level <= 65_536 && List.compare_length_with map 8 >= 0 then (
    let slots = Bytes.make level '\000' in
    List.iter
      (fun (i, b) ->
        if i >= 0 && i < level && Bytes.get slots i = '\000' then
          Bytes.set slots i (if b then '\002' else '\001'))
      map;
    List.init level (fun index ->
        let variable = level - 1 - index in
        {
          Term.operand_raw =
            (match Bytes.get slots variable with
            | '\002' -> Term.VDef (names.Term.one, [])
            | '\001' -> Term.VDef (names.zero, [])
            | _ -> Term.VRigid (variable, []));
        }))
  else
    List.init level (fun index ->
        let variable = level - 1 - index in
        {
          Term.operand_raw =
            (match List.assoc_opt variable map with
            | Some true -> Term.VDef (names.one, [])
            | Some false -> Term.VDef (names.zero, [])
            | None -> Term.VRigid (variable, []));
        })

(* A saturated path application or partial union can select its result
   before readback when the map directly fixes its deciding variable.
   In particular a right face alone cannot override a true left face. *)
let face_branch st names level map value =
  let endpoint id expected =
    id >= 0 && id < st.Term.global_count
    && Eval.interval_endpoint st (Term.VDef (id, [])) = Some expected
  in
  let select variable zero one =
    if variable < 0 || variable >= level then value
    else
      match List.assoc_opt variable map with
      | Some true when endpoint names.Term.one Term.Interval_one ->
          Term.tick st;
          one
      | Some false when endpoint names.zero Term.Interval_zero ->
          Term.tick st;
          zero
      | _ -> value
  in
  match value with
  | Term.VDef (id, spine) when id >= 0 && id < st.global_count -> (
      match (st.globals.(id).Term.definition, Eval.observed_spine st spine) with
      | ( Term.Primitive Term.Path_apply,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (variable, []) };
            Term.EApp _;
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
          ] ) ->
          let right = Eval.force_operand st right in
          let left = Eval.force_operand st left in
          select variable left right
      | ( Term.Primitive (Term.Partial_union _),
          [
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VRigid (variable, []) };
            Term.EApp _;
          ] ) ->
          let right = Eval.force_operand st right in
          let left = Eval.force_operand st left in
          select variable right left
      | ( Term.Primitive (Term.Partial_union _),
          [
            Term.EApp right;
            Term.EApp left;
            Term.EApp _;
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VDef (neg, negated) };
            Term.EApp _;
          ] )
        when neg >= 0 && neg < st.global_count
             &&
             match st.globals.(neg).Term.definition with
             | Term.Primitive (Term.Interval_negation ep) -> ep = names
             | _ -> false -> (
          match Eval.observed_spine st negated with
          | [ Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } ] ->
              let right = Eval.force_operand st right in
              let left = Eval.force_operand st left in
              select variable left right
          | _ -> value)
      | _ -> value)
  | _ -> value

(* Substitute one interval level in a checked wall. Carry the substitution
   through environments and neutral arguments without opening binders. Only
   recompute a changed head when we know how to replay its eliminations.
   The memo is private to this endpoint and compares physical nodes.
   Keep the direct-slot restriction for standalone substitution. Later
   conversions there rely on sharing established by the full readback. *)
let restrict_face_operand st ~nested names level map value =
  let eligible = function
    | Term.VLam (_, c) -> List.compare_length_with c.Term.env 48 <= 0
    | Term.VDef (id, _) when nested && id >= 0 && id < st.Term.global_count ->
        st.globals.(id).Term.definition
        = Term.Primitive (Term.Partial_union names)
    | _ -> false
  in
  match map with
  | [ (variable, point) ]
    when variable >= 0 && variable < level
         && st.call_inference = Term.Unique
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && eligible value -> (
      let exception Full in
      let start = st.fuel in
      let step () =
        if start - st.fuel >= 32_768 then raise Full;
        Term.tick st
      in
      let endpoint =
        Term.VDef ((if point then names.Term.one else names.zero), [])
      in
      let seen = ref [||] in
      let rec visit depth v =
        if depth <= 0 then raise Full;
        step ();
        match v with
        | Term.VRigid (k, []) ->
            if k <> variable then v else if nested then endpoint else raise Full
        | Term.VRigid (k, _) when k = variable -> raise Full
        | Term.VDef (_, [])
        | Term.VFlex (_, [])
        | Term.VLit _
        | Term.VLevel (_, []) ->
            v
        | _ when start - st.fuel < 64 -> node (depth - 1) v
        | _ -> (
            if Array.length !seen = 0 then seen := Array.make 512 [];
            let i = Hashtbl.hash_param 64 64 v land 511 in
            match List.assq_opt v !seen.(i) with
            | Some y -> y
            | None ->
                let before = st.fuel in
                let y = node (depth - 1) v in
                let bucket = !seen.(i) in
                if before - st.fuel >= 4 && List.length bucket < 8 then
                  !seen.(i) <- (v, y) :: bucket;
                y)
      and node depth v =
        match v with
        | Term.VLam (b, c) ->
            let env = cells depth c.Term.env in
            if env == c.env then v else Term.VLam (b, { c with Term.env })
        | Term.VPi (b, a, c) ->
            let dom = visit depth a in
            let env = cells depth c.Term.env in
            if dom == a && env == c.env then v
            else Term.VPi (b, dom, { c with Term.env })
        | Term.VCon (i, xs) ->
            let ys = cells depth xs in
            if ys == xs then v else Term.VCon (i, ys)
        | Term.VRigid (i, xs) ->
            let ys = spine depth xs in
            if ys == xs then v else Term.VRigid (i, ys)
        | Term.VFlex (i, xs) ->
            let ys = spine depth xs in
            if ys == xs then v else Term.VFlex (i, ys)
        | Term.VDef (i, xs)
        | Term.VBlocked (i, xs, _)
        | Term.VField_transport (i, xs) -> (
            let ys = spine depth xs in
            if ys == xs then v
            else if i < 0 || i >= st.global_count || st.globals.(i).Term.sealed
            then raise Full
            else
              match (st.globals.(i).Term.definition, v) with
              | (Term.Axiom | Term.Datatype _), Term.VDef _ -> Term.VDef (i, ys)
              | ( Term.Primitive
                    ( Term.Interval_negation _ | Term.Interval_min
                    | Term.Interval_max | Term.Partial_union _ | Term.Path_apply
                    | Term.Kan (Term.Transport, _) ),
                  _ ) ->
                  Eval.reapply st i ys
              | _ -> raise Full)
        | Term.VSort (Term.VUniverse a | Term.VStrict a | Term.VProposition a)
          ->
            if visit depth a == a then v else raise Full
        | Term.VLevel (_, xs) ->
            List.iter (fun (a, _) -> if visit depth a != a then raise Full) xs;
            v
        | Term.VSort _ | Term.VLit _ -> v
        | Term.VCall _ -> raise Full
      and cells ?(direct = false) depth = function
        | [] -> []
        | (x as cell) :: xs as all ->
            let x = Eval.force_operand st x in
            let y =
              match x with
              | Term.VRigid (i, []) when direct && i = variable ->
                  step ();
                  endpoint
              | _ -> visit depth x
            in
            let ys = cells ~direct (depth - 1) xs in
            if y == x && ys == xs then all
            else (if y == x then cell else { Term.operand_raw = y }) :: ys
      and spine depth = function
        | [] -> []
        | e :: xs as all ->
            if depth <= 0 then raise Full;
            let r =
              match e with
              | Term.EApp x ->
                  let x = Eval.force_operand st x in
                  let y = visit depth x in
                  if x == y then e else Term.EApp { Term.operand_raw = y }
              | Term.EProj _ ->
                  step ();
                  e
            in
            let ys = spine (depth - 1) xs in
            if r == e && ys == xs then all else r :: ys
      in
      let depth = min 256 (st.max_depth - st.depth) in
      try
        match value with
        | Term.VLam (b, c) ->
            let env = cells ~direct:true depth c.Term.env in
            Some
              (if env == c.env then value else Term.VLam (b, { c with Term.env }))
        | _ -> Some (visit depth value)
      with Full -> None)
  | _ -> None

(* A projected partial element can close over an entire binary system.
   Select the branch before quoting its field. Like [Eval.partial_union],
   pass canonical evidence even when the chosen function stays neutral.
   Its result can still depend on the point being substituted. *)
let projected_face st names level map value =
  match (map, value) with
  | ( [ _ ],
      Term.VLam
        ( binder,
          {
            Term.env = system :: _;
            body =
              Term.Proj
                ( Term.App (Term.Var 1, Term.App (Term.Def proof, Term.Var 0)),
                  field,
                  projection );
          } ) )
    when proof = Term.erased && st.Term.call_inference = Term.Unique -> (
      match Eval.force_operand st system with
      | Term.VDef (id, _) as system
        when id = st.faces.union && id >= 0 && id < st.global_count
             && Eval.can_reuse_opening st -> (
          let head = st.globals.(id) in
          match head.definition with
          | Term.Primitive (Term.Partial_union kit)
            when (not head.sealed) && kit = names ->
              let branch = face_branch st names level map system in
              if branch == system then Null
              else
                let call = Term.App (Term.Var 1, Term.Def Term.erased) in
                let body = Term.Proj (call, field, projection) in
                This
                  (Term.VLam
                     ( binder,
                       { Term.env = [ { Term.operand_raw = branch } ]; body } ))
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* In a short conversion, constructing the scope proof can cost more
   than quoting the operand. Wait 8,192 further steps after the capture
   threshold and retain the ordinary path outside conversion scopes. *)
let expensive_face st =
  st.Term.scope.opening_at >= 0 && st.fuel <= st.scope.capture_after - 8192

(* A quoted Glue side can expose the entire split as syntax. A literal
   pair needs only the field under observation. Keep this rule local to
   checked, visible record constructors and their declared projections. *)
let pair_component st field projection = function
  | Term.Lam (_, Term.App (Term.App (Term.Con mk, first), second))
    when (field = 0 || field = 1)
         && mk >= 0 && mk < st.Term.global_count && mk <> st.nat_suc
         && not st.globals.(mk).sealed -> (
      match st.globals.(mk).definition with
      | Term.Constructor { Term.datatype; fields = 2; _ } -> (
          let owner = Term.global st datatype in
          match owner.definition with
          | Term.Datatype info
            when (not owner.sealed) && info.record && info.defined
                 && Array.length info.projections = 2
                 && info.projections.(field) = projection
                 && not (Term.irrelevant_field info field) ->
              This (if field = 0 then first else second)
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* The first capture is i. Check the exact (~ i, i) prefix and the
   interval kit before choosing a branch at the assigned endpoint. *)
let complementary_faces st names = function
  | Term.App
      ( Term.App
          ( Term.App (Term.Def union, Term.Def level),
            Term.App (Term.Def neg, Term.Var 1) ),
        Term.Var 1 )
    when level = Term.erased
         && union = st.Term.faces.union
         && union >= 0 && union < st.global_count && neg >= 0
         && neg < st.global_count -> (
      let head = st.globals.(union) and inverse = st.globals.(neg) in
      (not (head.sealed || inverse.sealed))
      &&
      match (head.definition, inverse.definition) with
      | ( Term.Primitive (Term.Partial_union u),
          Term.Primitive (Term.Interval_negation n) ) ->
          u = names && n = names && names.zero >= 0
          && names.zero < st.global_count
          && names.one >= 0
          && names.one < st.global_count
          && st.globals.(names.zero).definition
             = Term.Primitive Term.Interval_zero
          && st.globals.(names.one).definition
             = Term.Primitive Term.Interval_one
      | _ -> false)
  | _ -> false

(* Slot zero will be replaced. Mark any other slot that might contain
   the assigned variable. Only inspect the selected syntax when at
   least one such slot exists. A mask overflow keeps the ordinary walk.
   Return the number of cells to charge, or zero on a miss. The cells are
   observed. *)
let rec face_slots variable term index uncertain = function
  | [] ->
      if uncertain = 0 || Eval.term_slots 2 term land uncertain = 0 then index
      else 0
  | _ when index >= 48 || index >= Sys.int_size - 1 -> 0
  | { Term.operand_raw = Term.VRigid (i, []) } :: tail when i <> variable ->
      face_slots variable term (index + 1) uncertain tail
  | { Term.operand_raw = Term.VDef (_, []) } :: tail ->
      face_slots variable term (index + 1) uncertain tail
  | _ :: tail ->
      face_slots variable term (index + 1) (uncertain lor (1 lsl index)) tail

let glue_field st names level map value =
  match (map, value) with
  | ( [ (variable, point) ],
      Term.VLam
        ( _,
          {
            Term.env = cell :: tail;
            body =
              Term.Proj
                ( Term.App
                    ( Term.App (Term.App (Term.App (faces, _), left), right),
                      Term.Def proof ),
                  field,
                  projection );
          } ) )
    when (match Eval.force_operand st cell with
         | Term.VRigid (k, []) -> k = variable && k >= 0 && k < level
         | _ -> false)
         && proof = Term.erased
         && st.Term.call_inference = Term.Unique
         && expensive_face st && Eval.can_reuse_opening st
         && complementary_faces st names faces -> (
      match
        pair_component st field projection (if point then right else left)
      with
      | Null -> Null
      | This term ->
          let cells =
            face_slots variable term 1 0 (Eval.observed_fields st tail)
          in
          if cells = 0 then Null
          else (
            Term.charge st (cells + 1);
            let endpoint =
              Term.VDef ((if point then names.one else names.zero), [])
            in
            let evidence = Term.VDef (Term.erased, []) in
            (* The branch proof and the outer proof precede the captures. *)
            This
              (Eval.eval st
                 ({ Term.operand_raw = evidence }
                 :: { Term.operand_raw = evidence }
                 :: { Term.operand_raw = endpoint }
                 :: tail)
                 term)))
  | _ -> Null

(* Share the full readback across sibling maps, still evaluating it
   separately in each environment. Between maps a successful solve
   increments [solved]. A failed trial restores both solutions and count.
   Neither quotation nor its guard escapes this comparison. *)
let compare_faces st names level maps left right (compare @ local) =
  let specialize () =
    st.Term.operand_capture = None && not (Eval.rewriting_active st)
  in
  let multiple = match maps with _ :: _ :: _ -> true | _ -> false in
  let operand value =
    let saved = ref None in
    fun map env ->
      if map = [] then value
      else if not (specialize ()) then
        Eval.eval st env (Eval.quote st level value)
      else
        let branch = face_branch st names level map value in
        match
          if branch != value || expensive_face st then
            restrict_face_operand st ~nested:true names level map branch
          else None
        with
        | Some v -> v
        | None ->
            let body =
              if (not multiple) || branch != value then
                Eval.quote st level branch
              else
                match !saved with
                | Some (solved, body) when st.solved = solved -> body
                | _ ->
                    let body = Eval.quote_faces st level value in
                    saved := Some (st.solved, body);
                    body
            in
            Eval.eval st env body
  in
  let left = operand left and right = operand right in
  let proof = Term.VDef (Term.erased, []) in
  let rec each = function
    | [] -> ()
    | map :: rest ->
        let env = if map = [] then [] else face_environment names level map in
        compare map
          (Eval.apply st (left map env) proof)
          (Eval.apply st (right map env) proof);
        each rest
  in
  each maps [@nontail]

(* A projected transport can keep a very large quoted family. Compare
   its syntax before opening both sides recursively. This is only a
   sufficient test for reflexivity. Check the complete rigid substitution,
   projection names, binder quantities and the terms on binders. For nested
   projections whose substitutions differ, read both bodies at the same
   fresh point, so no result crosses environments or solution states.

   One tick covers at most four applications and their immediate leaves.
   Only successful pairs of identical syntax objects can hit the local
   table. A hash collision, an unsupported shape or a failed comparison
   leaves the ordinary conversion in charge. *)
let same_transport_line st level ~nested (l : Term.closure) (r : Term.closure) =
  let rec env l r =
    match (l, r) with
    | ( { Term.operand_raw = Term.VRigid (x, []) } :: xs,
        { Term.operand_raw = Term.VRigid (y, []) } :: ys )
      when x = y ->
        Term.tick st;
        env xs ys
    | [], [] -> true
    | _ -> false
  in
  let fuel = st.Term.fuel in
  let buckets = 8192 and ways = 8 in
  let table = ref [||] in
  let rec term d a b =
    if a == b then true
    else
      match (a, b) with
      | Term.Var a, Term.Var b
      | Term.Def a, Term.Def b
      | Term.Con a, Term.Con b
      | Term.Meta a, Term.Meta b ->
          a = b
      | _ ->
          if d = 0 || fuel - st.fuel >= 8_388_608 then false
          else (
            Term.tick st;
            let start = st.fuel in
            let large =
              fuel - start > 4096
              &&
              match a with
              | Term.App (Term.App _, _) | Term.Lam _ | Term.Pi _ -> true
              | _ -> false
            in
            let key =
              if large then Hashtbl.hash_param 6 24 a land (buckets - 1) else 0
            in
            let next = key * ways in
            let rec hit i =
              if i = ways then false
              else
                match !table.(next + i) with
                | None -> false
                | Some (x, y) -> (x == a && y == b) || hit (i + 1)
            in
            if large && Array.length !table > 0 && hit 0 then true
            else
              let result =
                match (a, b) with
                | ( Term.App (Term.App (Term.App (Term.App (f, i), j), x), a),
                    Term.App (Term.App (Term.App (Term.App (g, k), l), y), b) )
                  ->
                    term (d - 1) f g
                    && term (d - 1) i k
                    && term (d - 1) j l
                    && term (d - 1) x y
                    && term (d - 1) a b
                | Term.App (Term.App (f, x), a), Term.App (Term.App (g, y), b)
                  ->
                    term (d - 1) f g && term (d - 1) x y && term (d - 1) a b
                | Term.App (f, a), Term.App (g, b) ->
                    term (d - 1) f g && term (d - 1) a b
                | Term.Proj (a, i, p), Term.Proj (b, j, q) ->
                    i = j && p = q && term (d - 1) a b
                | Term.Lam (x, a), Term.Lam (y, b) ->
                    binder (d - 1) x y && term (d - 1) a b
                | Term.Pi (x, t, a), Term.Pi (y, u, b) ->
                    binder (d - 1) x y && term (d - 1) t u && term (d - 1) a b
                | Term.Sort (Term.Universe a), Term.Sort (Term.Universe b)
                | Term.Sort (Term.Proposition a), Term.Sort (Term.Proposition b)
                | Term.Sort (Term.Strict a), Term.Sort (Term.Strict b) ->
                    term (d - 1) a b
                | Term.Sort (Term.Omega x), Term.Sort (Term.Omega y)
                | ( Term.Sort (Term.Proposition_omega x),
                    Term.Sort (Term.Proposition_omega y) )
                | ( Term.Sort (Term.Strict_omega x),
                    Term.Sort (Term.Strict_omega y) ) ->
                    x = y
                | ( Term.Sort Term.Interval_universe,
                    Term.Sort Term.Interval_universe )
                | Term.Sort Term.Size_universe, Term.Sort Term.Size_universe
                | Term.Sort Term.Level_universe, Term.Sort Term.Level_universe
                  ->
                    true
                | Term.Lit a, Term.Lit b -> Term.equal_literals a b
                | _ -> false
              in
              if result && large && start - st.fuel > 8 then (
                if Array.length !table = 0 then
                  table := Array.make (buckets * ways) None;
                Array.blit !table next !table (next + 1) (ways - 1);
                !table.(next) <- Some (a, b));
              result)
  and binder d a b =
    a == b
    || a.Term.visibility = b.Term.visibility
       && a.irrelevant = b.irrelevant
       && a.erased = b.erased
       && (match (a.tactic, b.tactic) with
          | None, None -> true
          | Some a, Some b -> term d a b
          | _ -> false)
       &&
       match (a.transport_levels, b.transport_levels) with
       | Term.Unknown_levels, Term.Unknown_levels -> true
       | Term.Closed_levels (a, b), Term.Closed_levels (c, e) -> a = c && b = e
       | Term.Open_levels (a, b), Term.Open_levels (c, e) ->
           term d a c && term d b e
       | _ -> false
  in
  let depth = min 256 (st.max_depth - st.depth) in
  if
    env
      (Eval.observed_fields st l.Term.env)
      (Eval.observed_fields st r.Term.env)
    && term depth l.body r.body
  then true
  else if nested then
    let quote c =
      Eval.quote_line st (level + 1)
        (Eval.instantiate st c (Term.VRigid (level, [])))
    in
    term depth (quote l) (quote r)
  else false

(* The application has already compared the four operands. Its image
   may be precisely the same level and endpoints, with the carrier
   under a constant interval lambda. Check the actual images: neither
   an identifier nor the function's type proves that it forwarded its
   arguments. Restrict the environment lookup to the four call slots. *)
let forwarded_path st arguments image =
  match (arguments, Eval.observed st image) with
  | ( [ Term.EApp y; Term.EApp x; Term.EApp carrier; Term.EApp level ],
      Term.VDef
        ( path,
          [
            Term.EApp y';
            Term.EApp x';
            Term.EApp
              {
                Term.operand_raw =
                  Term.VLam (binder, { Term.body = Term.Var k; env });
              };
            Term.EApp level';
          ] ) )
    when path = st.Term.faces.path && path >= 0 && k > 0 && k <= 4
         && binder.visibility = Term.Explicit
         && (not (binder.irrelevant || binder.erased))
         && level == level' && x == x' && y == y' -> (
      match List.nth_opt env (k - 1) with
      | Some value -> value == carrier
      | None -> false)
  | _ -> false

type lambda_read = {
  cost : int;
  mutable holds : int;
  left_binder : Term.binder;
  left_closure : Term.closure;
  right_binder : Term.binder;
  right_closure : Term.closure;
  level_at : int;
  depth_at : int;
}

(* A read can certify that solving would follow exactly the same branches.
   Any decision depending on the mode invalidates that certificate, even
   when the read later succeeds through another branch. *)
type comparison =
  | Read
  | Solve
  | Inspect of {
      mutable replay : bool;
      mutable spine_delay : int;
      mutable spine_shift : int;
      mutable after : int;
      mutable lambdas : lambda_read or_null array;
    }

(* Direct Glue reductions shorten repeated inspections. Admit a completed
   body after 192 steps, keeping the initial delay, table size and probe
   backoff independent of the admission cost. *)
let[@inline] inspect st @ local =
  if st.Term.operand_capture = None && not (Eval.rewriting_active st) then
    exclave_
    Inspect
      {
        replay = false;
        spine_delay = 0;
        spine_shift = 0;
        after = st.fuel - 4096;
        lambdas = [||];
      }
  else Read

let[@inline] can_solve (mode @ local) =
  match mode with
  | Read -> false
  | Solve -> true
  | Inspect probe ->
      probe.replay <- true;
      false

type graph_pair =
  | Captures of Term.closure @@ global * Term.closure @@ global
  | Spines of Term.spine @@ global * Term.spine @@ global

(* Identical lambda code can close over independently built copies of the
   same value graph. Establish reflexivity on that graph before opening the
   bodies. Only direct conversion can inspect a projection solution. Neither
   spine comparison nor retained evidence depends on the current solutions.
   A different capture or a local limit leaves ordinary unification in charge. *)
let matching_graph st ~project budget (pair @ local) =
  let scope = st.Term.scope in
  let retain = match pair with Captures _ -> true | Spines _ -> false in
  let start = st.fuel in
  let step () =
    if start - st.fuel >= budget then false
    else (
      Term.tick st;
      true)
  in
  (* A solved meta can select one of its arguments without evaluating
     any of them. The spine is newest first, just like de Bruijn indices.
     Require exactly the supplied number of lambdas and a bare variable
     in the selected slot. Count successful projections so no enclosing
     pair can publish evidence that a trial might roll back. *)
  let projections = ref 0 in
  let selects id spine level =
    let rec body arity args term =
      arity <= 32 && step ()
      &&
      match (args, term) with
      | Term.EApp _ :: rest, Term.Lam (_, inner) -> body (arity + 1) rest inner
      | [ Term.EApp _ ], Term.Var index when index >= 0 && index < arity -> (
          match List.nth (Eval.observed_spine st spine) index with
          | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) }
            when slot = level ->
              incr projections;
              true
          | _ -> false)
      | _ -> false
    in
    match st.metas.(id).solution with
    | Some (Term.VLam (_, { Term.body = term; env = [] })) -> body 1 spine term
    | _ -> false
  in
  let rec same depth a b =
    a == b
    || depth > 0 && step ()
       &&
       match (a, b) with
       | Term.VRigid (i, []), Term.VRigid (j, [])
       | Term.VDef (i, []), Term.VDef (j, []) ->
           i = j
       | Term.VLit i, Term.VLit j -> i == j
       | Term.VFlex (id, args), Term.VRigid (level, [])
       | Term.VRigid (level, []), Term.VFlex (id, args) ->
           project && selects id args level
       | _
         when (not retain)
              || (start - st.fuel < 96 && Array.length scope.Term.captures = 0)
         ->
           node (depth - 1) a b
       | _ ->
           if Array.length scope.captures = 0 then
             scope.captures <- Array.make 2048 [];
           let slot = Hashtbl.hash_param 128 128 a land 2047 in
           let seen = scope.captures.(slot) in
           List.exists (fun (x, y) -> a == x && b == y) seen
           ||
           let before = st.fuel in
           let count = !projections in
           let equal = node (depth - 1) a b in
           (if equal && count = !projections && before - st.fuel >= 8 then
              let pairs = scope.captures.(slot) in
              (* Repeated copies of the same graph hash alike but have
                 distinct identities. A full bucket must still admit
                 a completed pair for the next shared edge. *)
              let keep =
                if List.length pairs < 16 then pairs else List.take 15 pairs
              in
              scope.captures.(slot) <- (a, b) :: keep);
           equal
  and node depth a b =
    match (a, b) with
    | Term.VRigid (i, s), Term.VRigid (j, t)
    | Term.VDef (i, s), Term.VDef (j, t)
    | Term.VField_transport (i, s), Term.VField_transport (j, t)
    | Term.VFlex (i, s), Term.VFlex (j, t) ->
        i = j && spine depth s t
    | Term.VCall (i, s, x), Term.VCall (j, t, y) ->
        i = j && spine depth s t && same depth x y
    | Term.VBlocked (i, s, k), Term.VBlocked (j, t, l) ->
        k = l && i = j && spine depth s t
    | Term.VCon (i, xs), Term.VCon (j, ys) -> i = j && values depth xs ys
    | Term.VLam (p, c), Term.VLam (q, d) -> p == q && closure depth c d
    | Term.VPi (p, x, c), Term.VPi (q, y, d) ->
        p == q && same depth x y && closure depth c d
    | Term.VSort (Term.VUniverse x), Term.VSort (Term.VUniverse y) ->
        same depth x y
    | Term.VLevel (i, xs), Term.VLevel (j, ys) -> i = j && levels depth xs ys
    | _ -> false
  and levels depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | (x, i) :: xs, (y, j) :: ys ->
        i = j && step () && same depth x y && levels depth xs ys
    | _ -> false
  and values depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | x :: xs, y :: ys ->
        step ()
        && same depth (Eval.force_operand st x) (Eval.force_operand st y)
        && values depth xs ys
    | _ -> false
  and cells depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | x :: xs, y :: ys ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        step () && same depth x y && cells depth xs ys
    | _ -> false
  and spine depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | Term.EApp x :: xs, Term.EApp y :: ys ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        step () && same depth x y && spine depth xs ys
    | Term.EProj (i, j) :: xs, Term.EProj (k, l) :: ys ->
        i = k && j = l && step () && spine depth xs ys
    | _ -> false
  and closure depth (c : Term.closure) d =
    c.Term.body == d.Term.body && cells depth c.env d.env
  in

  let depth = min 256 (st.max_depth - st.depth) in
  match pair with
  | Captures (left, right) -> closure depth left right
  | Spines (left, right) -> spine depth left right

let matching_captures st budget left right =
  matching_graph st ~project:false budget
    (stack_ Captures (left, right)) [@nontail]

(* Exact agreement of the unforced arguments proves reflexivity without
   walking the clauses for polarity. Keep this probe below the threshold
   for retaining pairs. A difference still needs ordinary comparison,
   including the special treatment of erased arguments. *)
let matching_spines st left right =
  st.Term.call_inference = Term.Unique
  && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  && (matching_graph st ~project:false 64
        (stack_ Spines (left, right)) [@nontail])

(* Failed spine tests cost up to 64 ticks. During one read-only inspection
   space further tests by both the last miss cost and the run of misses.
   Always sample again within 256 candidates. A hit restores full sampling.
   A bypass runs ordinary polarity and argument comparison. *)
let probe_spines st (mode @ local) left right =
  match mode with
  | Read | Solve -> matching_spines st left right
  | Inspect p when p.spine_delay > 0 ->
      p.spine_delay <- p.spine_delay - 1;
      false
  | Inspect p ->
      let before = st.Term.fuel in
      if matching_spines st left right then (
        p.spine_shift <- 0;
        true)
      else
        let cost = before - st.fuel in
        if cost > 0 then (
          p.spine_delay <- min 255 (cost lsl p.spine_shift);
          p.spine_shift <- min 5 (p.spine_shift + 1));
        false

let same_captures st left right =
  let project =
    st.Term.call_inference = Term.Unique
    && st.scope.flexible_scrutinee = Null
    && not st.scope.reading_line
  in
  let equal =
    matching_graph st ~project 65_536 (stack_ Captures (left, right)) [@nontail]
  in
  if not equal then st.Term.scope.capture_after <- st.fuel - 256;
  equal

(* A completed lambda inspection is evidence for this ordered pair only.
   Require the same code and exact captured graphs at this binder level.
   A shallower caller has at least the depth available on the first visit.
   The enclosing inspection keeps any replay request, including one from a
   child of a failed comparison. No entry crosses into a solving walk. *)
let lambda_buckets = 32
let lambda_ways = 4
let costly_read = 262_144
let max_holds = 64

let lambda_slot (left : Term.closure) =
  let bucket = Hashtbl.hash_param 16 48 left land (lambda_buckets - 1) in
  bucket * lambda_ways

let seen_lambda st table level a (l : Term.closure) b (r : Term.closure) =
  let slot = lambda_slot l in
  let rec find i =
    if i = lambda_ways then false
    else
      match table.(slot + i) with
      | Null -> false
      | This p ->
          p.level_at = level
          && st.Term.depth <= p.depth_at
          && a == p.left_binder && b == p.right_binder
          && l.Term.body == p.left_closure.body
          && r.Term.body == p.right_closure.body
          && (l == p.left_closure || matching_captures st 512 l p.left_closure)
          && (r == p.right_closure || matching_captures st 512 r p.right_closure)
          || find (i + 1)
  in
  find 0

(* Keep the most expensive completed body at the front for at most
   [max_holds] cheaper insertions. The other slots keep rotating. Once
   displaced, a protected entry ages out normally. Hits never renew it. *)
let save_lambda st table level a l b r cost =
  let slot = lambda_slot l in
  let keep =
    match table.(slot) with
    | This p when p.cost >= costly_read && p.cost > cost && p.holds < max_holds
      ->
        p.holds <- p.holds + 1;
        1
    | _ -> 0
  in
  let first = slot + keep in
  Array.blit table first table (first + 1) (lambda_ways - 1 - keep);
  table.(first) <-
    This
      {
        cost;
        holds = 0;
        left_binder = a;
        left_closure = l;
        right_binder = b;
        right_closure = r;
        level_at = level;
        depth_at = st.Term.depth;
      }

(* Keep products factored until a complete clause is ready. Appending a
   list at each meet or join copies the same prefix quadratically on a
   left-associated input. The two stacks below also keep the traversal off
   the call stack. Preserve left-major product order, duplicate clauses,
   and both polarities of a variable. Only face assignment drops conflicts. *)
module Interval_form = struct
  type formula =
    | Zero
    | One
    | Atom of (Term.value * bool)
    | Product of formula * formula
    | Sum of formula * formula

  type pending =
    | Done
    | Left of Term.value * bool * bool * pending
    | Right of formula * bool * pending

  let clauses st root =
    let rec visit term rest rev length choices acc =
      Term.tick st;
      match term with
      | Zero -> resume choices acc
      | One -> next rest rev length choices acc
      | Atom literal -> next rest (literal :: rev) (length + 1) choices acc
      | Product (a, b) -> visit a (b :: rest) rev length choices acc
      | Sum (a, b) ->
          visit a rest rev length ((b, rest, rev, length) :: choices) acc
    and next rest rev length choices acc =
      match rest with
      | t :: rest -> visit t rest rev length choices acc
      | [] ->
          Term.charge st length;
          resume choices (List.rev rev :: acc)
    and resume choices acc =
      match choices with
      | [] -> List.rev acc
      | (t, rest, rev, length) :: choices -> visit t rest rev length choices acc
    in
    visit root [] [] 0 [] []

  let form st value =
    let rec read value positive pending =
      Term.tick st;
      let value = Eval.force st value in
      match Eval.interval_view st value with
      | Eval.Interval_endpoint endpoint ->
          finish
            (if endpoint = Term.Interval_one = positive then One else Zero)
            pending
      | Eval.Interval_complement inner -> read inner (not positive) pending
      | Eval.Interval_meet (left, right) ->
          read right positive (Left (left, positive, positive, pending))
      | Eval.Interval_join (left, right) ->
          read right positive (Left (left, positive, not positive, pending))
      | Eval.Interval_atom -> (
          let literal = (value, positive) in
          match pending with
          | Done -> [ [ literal ] ]
          | _ -> finish (Atom literal) pending)
    and finish term = function
      | Done -> (
          match term with
          | Zero -> []
          | One -> [ [] ]
          | Atom literal -> [ [ literal ] ]
          | Product (Atom a, Atom b) ->
              Term.charge st 2;
              [ [ a; b ] ]
          | Sum (Atom a, Atom b) -> [ [ a ]; [ b ] ]
          | _ -> clauses st term)
      | Left (left, positive, product, rest) ->
          read left positive (Right (term, product, rest))
      | Right (right, product, rest) ->
          let combined =
            match (term, right) with
            | Zero, x | x, Zero -> if product then Zero else x
            | (One, x | x, One) when product -> x
            | _ -> if product then Product (term, right) else Sum (term, right)
          in
          finish combined rest
    in
    read value true Done
end

let interval_form = Interval_form.form

(* Keep the order of first occurrences, even on sparse levels. A short
   clause needs no index. Otherwise use at most one byte per literal and
   a balanced tree for variables outside this range. *)
module Face_slots = Map.MakePortable (Int)

let face_assignment st (inspect @ local) clause =
  let add map i positive previous =
    match previous with
    | Some b when b <> positive -> None
    | Some _ -> Some map
    | None -> Some ((i, positive) :: map)
  in
  let rec walk (lookup @ local) map = function
    | [] -> Some map
    | (atom, positive) :: rest -> (
        match inspect atom with
        | Term.VRigid (i, []) -> (
            match add map i positive (lookup map i positive) with
            | None -> None
            | Some map -> walk lookup map rest)
        | _ -> walk lookup map rest)
  in
  if List.compare_length_with clause 8 < 0 then
    walk (fun map i _ -> List.assoc_opt i map) [] clause [@nontail]
  else
    let dense = Bytes.make (min 65536 (List.length clause)) '\000' in
    let sparse = ref (Face_slots.of_list []) in
    let lookup _ i positive =
      Term.tick st;
      if i >= 0 && i < Bytes.length dense then
        match Bytes.get dense i with
        | '\000' ->
            Bytes.set dense i (if positive then '\002' else '\001');
            None
        | c -> Some (c = '\002')
      else
        match Face_slots.find_opt i !sparse with
        | Some _ as old -> old
        | None ->
            sparse := Face_slots.add i positive !sparse;
            None
    in
    walk lookup [] clause [@nontail]

(* For a large rigid DNF, attach each right clause to one of its least
   frequent signed variables. A matching left clause must contain that
   pivot. Stamps make the remaining literal tests constant time. No
   complement law or consistency check applies to De Morgan equality. *)
module Rigid_clauses = struct
  type literal = {
    mutable count : int;
    mutable seen : int;
    mutable clauses : literal list list;
  }

  let large form =
    List.compare_length_with form 8 >= 0
    || List.exists (fun c -> List.compare_length_with c 8 >= 0) form

  let below st level left right =
    let exception General in
    let exception Top in
    let fresh () = { count = 0; seen = 0; clauses = [] } in
    let missing = fresh () in
    let width =
      List.fold_left
        (fun count c ->
          Term.tick st;
          min 65536 (count + List.length c))
        0 right
    in
    let size = min width (max 0 level) in
    let dense = Array.make (2 * size) missing in
    let sparse = ref (Face_slots.of_list []) in
    let slot create = function
      | Term.VRigid (i, []), p -> (
          Term.tick st;
          if i >= 0 && i < size then (
            let key = (2 * i) + Bool.to_int p in
            if create && dense.(key) == missing then dense.(key) <- fresh ();
            dense.(key))
          else
            match Face_slots.find_opt i !sparse with
            | Some (yes, no) -> if p then yes else no
            | None when create ->
                let yes = fresh () and no = fresh () in
                sparse := Face_slots.add i (yes, no) !sparse;
                if p then yes else no
            | None -> missing)
      | _ -> raise General
    in
    let register atom =
      let x = slot true atom in
      x.count <- x.count + 1;
      x
    in
    let attach = function
      | [] -> raise Top
      | first :: rest as clause ->
          let pivot =
            List.fold_left
              (fun x y -> if x.count <= y.count then x else y)
              first rest
          in
          pivot.clauses <- clause :: pivot.clauses
    in
    let covers stamp clause =
      let mark pivots atom =
        let x = slot false atom in
        if x == missing || x.seen = stamp then pivots
        else (
          x.seen <- stamp;
          if x.clauses = [] then pivots else x.clauses :: pivots)
      in
      let pivots = List.fold_left mark [] clause in
      List.exists
        (List.exists
           (List.for_all (fun x ->
                Term.tick st;
                x.seen = stamp)))
        pivots
    in
    let rec all stamp = function
      | [] -> true
      | clause :: rest ->
          Term.tick st;
          covers stamp clause && all (stamp + 1) rest
    in
    try
      right |> List.map (List.map register) |> List.iter attach;
      Some (all 1 left)
    with
    | General -> None
    | Top -> Some true
end

let checked_absurd st id =
  id >= 0
  &&
  match Term.global st id with
  | {
   Term.absurd_lambda = true;
   Term.sealed = false;
   Term.definition =
     Term.Function
       { Term.tree = Some _; Term.builtin = None; Term.constant = None };
   _;
  } ->
      true
  | _ -> false

(* After inversion has had its chance, congruence of two blocked calls
   only reads the arguments. A flexible head opposite a rigid variable
   or a permanently stuck call cannot pass that read. Look for a witness
   near the end without opening either argument or comparing dependent
   types out of order. The caller still postpones the entire equation. *)
let blocked_read st left right =
  let different input other =
    match input with
    | Term.VFlex (m, _) ->
        (match other with
        | Term.VRigid _ -> true
        | Term.VBlocked (_, _, blocker) -> blocker = Term.rigid
        | _ -> false)
        && ((not (Term.meta_solved st m))
           ||
           match st.scope.flexible_scrutinee with
           | This arg -> input == arg
           | Null -> false)
    | _ -> false
  in
  let rec check remaining left right =
    if remaining = 0 then false
    else
      match (left, right) with
      | Term.EApp x :: xs, Term.EApp y :: ys ->
          let x = Eval.force_operand st x in
          let y = Eval.force_operand st y in
          Term.tick st;
          different x y || different y x || check (remaining - 1) xs ys
      | _ -> false
  in
  Eval.can_reuse_opening st && check 8 left right

(* A lifted alias can pass its parameters on to a projection. A call
   under the lambda must forward captures in de Bruijn order, starting
   at slot one. The inner helper only supplies parameters to a field.
   Require the exact number of plain binders in both current trees. *)
let rec projection_alias st ~captures count = function
  | Term.App (prefix, arg)
    when count < 32
         && ((not captures)
            || match arg with Term.Var i -> i = count + 1 | _ -> false) ->
      projection_alias st ~captures (count + 1) prefix
  | Term.Def id when count > 0 && id >= 0 && id < st.Term.global_count -> (
      let rec body n = function
        | Term.Bind next when n > 0 -> body (n - 1) next
        | Term.Body term when n = 0 -> This term
        | _ -> Null
      in
      let global = st.globals.(id) in
      match global.definition with
      | Term.Function { tree = Some tree; builtin = None; _ }
        when not global.sealed ->
          #(count, body count tree)
      | _ -> #(0, Null))
  | _ -> #(0, Null)

let matches_field st index projection term =
  match Eval.pending_field st 0 term with
  | Term.Field_call plan -> plan.field = index && plan.projection = projection
  | _ -> false

(* Match r.i.j against another direct projection or an alias computing
   outer (getter r). The getter returns the inner field awaiting its
   receiver. Its parameters and the outer field's parameters cannot
   affect either selection. Slot zero denotes a miss, never a capture. *)
let projected_receiver st i p j q = function
  | Term.Proj (Term.Proj (Term.Var v, a, u), b, w)
    when a = i && u = p && b = j && w = q ->
      v
  | Term.App _ as head -> (
      match projection_alias st ~captures:true 0 head with
      | #(n, This (Term.App (outer, Term.App (getter, Term.Var r))))
        when r >= 0 && r < n && matches_field st j q outer -> (
          match projection_alias st ~captures:false 0 getter with
          | #(_, This inner) when matches_field st i p inner -> r + 1
          | _ -> 0)
      | _ -> 0)
  | _ -> 0

let same_rigid_capture xs x ys y =
  x > 0 && y > 0 && x <= 32 && y <= 32
  &&
  (* Conservative: cells that are not plain rigid variables differ. *)
  match
    ( (Term.lookup xs (x - 1)).Term.operand_raw,
      (Term.lookup ys (y - 1)).Term.operand_raw )
  with
  | Term.VRigid (i, []), Term.VRigid (j, []) -> i = j
  | _ -> false

(* Both bodies project the same rigid variable, apply the result to
   the same fresh argument and then to the same captured variable.
   No elimination can reduce or ask for solving permission. *)
let same_projected_relation st (l : Term.closure) (r : Term.closure) =
  match (l.body, r.body) with
  | ( Term.App (Term.App (lh, Term.Var 0), Term.Var x),
      Term.App (Term.App (rh, Term.Var 0), Term.Var y) )
    when st.Term.call_inference = Term.Unique
         && Eval.can_reuse_opening st
         && same_rigid_capture l.env x r.env y -> (
      match (lh, rh) with
      | Term.Proj (Term.Proj (Term.Var v, i, p), j, q), _ ->
          same_rigid_capture l.env v r.env (projected_receiver st i p j q rh)
      | _, Term.Proj (Term.Proj (Term.Var v, i, p), j, q) ->
          same_rigid_capture r.env v l.env (projected_receiver st i p j q lh)
      | _ -> false)
  | _ -> false

(* A datatype can take a projected relation as its final parameter.
   Discharge the application together only for a short rigid prefix.
   Comparing these variables and single projections cannot request
   solving or change the answer for any later parameter. Both spines are
   observed. *)
let rec same_rigid_parameters remaining left right =
  match (left, right) with
  | [], [] -> true
  | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: xs,
      Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: ys )
    when remaining > 0 && i = j ->
      same_rigid_parameters (remaining - 1) xs ys
  | ( Term.EApp { Term.operand_raw = Term.VRigid (i, [ Term.EProj (a, p) ]) }
      :: xs,
      Term.EApp { Term.operand_raw = Term.VRigid (j, [ Term.EProj (b, q) ]) }
      :: ys )
    when remaining > 0 && i = j && a = b && p = q ->
      same_rigid_parameters (remaining - 1) xs ys
  | _ -> false

let projected_family st (mode @ local) left right =
  match (mode, Eval.observed_spine st left, Eval.observed_spine st right) with
  | ( Inspect _,
      Term.EApp { Term.operand_raw = Term.VLam (_, l) } :: xs,
      Term.EApp { Term.operand_raw = Term.VLam (_, r) } :: ys ) ->
      same_projected_relation st l r && same_rigid_parameters 8 xs ys
  | _ -> false

let rec same st level left right =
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
        Term.arguments = st.argument_depth;
        Term.guarded = false;
      }
      :: st.postponed
  else raise Term.Mismatch

(* Congruence is sufficient even if transporting the function would
   expand a large dependent type. Never solve its inputs by inversion.
   When the read fails, ordinary forcing exposes the pointwise rule. *)
and same_field_transport st level left right =
  match (left, right) with
  | Term.VField_transport (i, xs), Term.VField_transport (j, ys)
    when i = j
         && st.Term.operand_capture = None
         && not (Eval.rewriting_active st) ->
      Term.tick st;
      Term.enter st;
      let equal = same_spine st level xs ys in
      st.depth <- st.depth - 1;
      equal
  | _ -> false

and unify st (mode @ local) level left right =
  if
    left != right
    && (not (same_field_transport st level left right))
    && not
         (st.Term.call_inference <> Term.Unique
         && mode = Solve
         && lossy_compare st level left right)
  then (
    Term.tick st;
    Term.enter st;
    (match (force_record st left, force_record st right) with
    (* Structural equality of the raw captures survives a solution change.
       Keep evaluated openings and completed reads tied to their solutions. *)
    | Term.VLam (a, l), Term.VLam (b, r)
      when a == b && l.Term.body == r.Term.body
           && st.fuel <= st.scope.capture_after
           && st.scope.opening_at >= 0 && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && same_captures st l r ->
        ()
    | Term.VLam (a, l), Term.VLam (b, r) -> (
        match mode with
        | Inspect _ when same_projected_relation st l r -> ()
        | Inspect p when st.fuel <= p.after && Eval.can_reuse_opening st ->
            let start = st.fuel in
            if
              Array.length p.lambdas = 0
              || not (seen_lambda st p.lambdas level a l b r)
            then (
              (* Pay for an unsuccessful graph comparison with at least
                 as much ordinary work before the next probe. *)
              let before = st.fuel in
              p.after <- before - (start - before);
              unify_lambdas st mode level a l b r;
              let cost = before - st.fuel in
              if cost >= 192 then (
                if Array.length p.lambdas = 0 then
                  p.lambdas <- Array.make (lambda_buckets * lambda_ways) Null;
                save_lambda st p.lambdas level a l b r cost))
        | _ -> unify_lambdas st mode level a l b r)
    | Term.VLam _, Term.VDef (id, spine) when partial_element st id spine ->
        unify_on_faces st mode level id spine left
    | Term.VDef (id, spine), Term.VLam _ when partial_element st id spine ->
        unify_on_faces st mode level id spine right
    (* Extending the context for function eta would put a fresh argument
       after the interval. A path-valued line likewise loses the original
       six arguments of path application when eta adds a coordinate.
       Solve the whole line while the point is still newest.
       Assignment checks both faces and rolls back a blocked candidate. *)
    | Term.VBlocked (id, blocked, _), (Term.VLam (binder, _) as rhs)
    | (Term.VLam (binder, _) as rhs), Term.VBlocked (id, blocked, _)
      when binder.Term.visibility = Term.Explicit
           && (not (binder.irrelevant || binder.erased))
           && st.faces.path >= 0 && path_application st id && can_solve mode
           && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && (match Eval.observed_spine st blocked with
              | [
               Term.EApp { Term.operand_raw = Term.VRigid (i, []) };
               Term.EApp path;
               _;
               _;
               Term.EApp family;
               _;
              ]
                when i = level - 1 -> (
                  let path = Eval.force_operand st path in
                  let family = Eval.force_operand st family in
                  match Eval.force st path with
                  | Term.VFlex _ -> (
                      match
                        Eval.force st
                          (Eval.apply st family (Term.VRigid (i, [])))
                      with
                      | Term.VDef
                          ( p,
                            [
                              Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _;
                            ] )
                        when p = st.faces.path
                             && st.call_inference = Term.Unique ->
                          true
                      | Term.VPi (b, _, _) ->
                          b.Term.visibility = Term.Explicit
                          && not (b.irrelevant || b.erased)
                      | _ -> false)
                  | _ -> false)
              | _ -> false)
           && assign_path st level blocked rhs ->
        ()
    | Term.VLam (binder, closure), other ->
        (* Eta must supply the same erased argument as an explicit call
           to the neutral function would receive. *)
        let fresh =
          if binder.Term.irrelevant then Term.VDef (Term.erased, [])
          else Term.VRigid (level, [])
        in
        unify st mode (level + 1)
          (Eval.instantiate st closure fresh)
          (Eval.apply st other fresh)
    | other, Term.VLam (binder, closure) ->
        let fresh =
          if binder.Term.irrelevant then Term.VDef (Term.erased, [])
          else Term.VRigid (level, [])
        in
        unify st mode (level + 1)
          (Eval.apply st other fresh)
          (Eval.instantiate st closure fresh)
    | ( Term.VPi (left_binder, left_domain, left),
        Term.VPi (right_binder, right_domain, right) ) ->
        if
          left_binder.Term.visibility <> right_binder.Term.visibility
          || left_binder.irrelevant <> right_binder.irrelevant
          || left_binder.erased <> right_binder.erased
        then raise Term.Mismatch;
        unify st mode level left_domain right_domain;
        let fresh = Term.VRigid (level, []) in
        let pending = st.postponed in
        unify st mode (level + 1)
          (Eval.instantiate st left fresh)
          (Eval.instantiate st right fresh);
        if
          st.postponed != pending
          && left.Term.body == right.Term.body
          && left_binder.visibility = Term.Explicit
          && (not (left_binder.irrelevant || left_binder.erased))
          && st.faces.path >= 0 && st.operand_capture = None
          && (not (Eval.rewriting_active st))
          && can_solve mode
        then recover_function_line st level pending left.env right.env
    | Term.VSort left, Term.VSort right -> unify_sort st mode level left right
    | (Term.VLevel _ as left), right | left, (Term.VLevel _ as right) ->
        unify_level st mode level left right
    | Term.VLit left, Term.VLit right ->
        if not (Term.equal_literals left right) then raise Term.Mismatch
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, [ argument ]) )
      when constructor = st.nat_suc ->
        let argument = Eval.force_operand st argument in
        unify st mode level (literal_predecessor st number argument) argument
    | ( Term.VCon (constructor, [ argument ]),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_suc ->
        let argument = Eval.force_operand st argument in
        unify st mode level argument (literal_predecessor st number argument)
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, []) )
    | ( Term.VCon (constructor, []),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_zero ->
        if not (Term.natural_zero number) then raise Term.Mismatch
    | Term.VCon (s, [ x ]), Term.VCon (t, [ y ]) when s = st.nat_suc && t = s ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        let #(x, y) = cancel_offsets st x y in
        unify st mode level x y
    | Term.VCon (left, left_fields), Term.VCon (right, right_fields) ->
        if left <> right then raise Term.Mismatch;
        unify_values st mode level left_fields right_fields
    | Term.VRigid (left, left_spine), Term.VRigid (right, right_spine) ->
        if left <> right then raise Term.Mismatch;
        unify_spine st mode level left_spine right_spine
    | Term.VFlex (left_meta, left_spine), Term.VFlex (right_meta, right_spine)
      ->
        if left_meta = right_meta then (
          if Term.meta_frozen st left_meta then
            unify_spine st mode level left_spine right_spine
          else if not (same_spine st level left_spine right_spine) then
            postpone st mode level left right)
        else if not (can_solve mode) then raise Term.Mismatch
        else if
          (* Either side may be the one whose scope contains the other; a
             metavariable that is kept is tried last, and of two that are
             kept the older. *)
          not
            (if
               st.metas.(left_meta).Term.kept
               && ((not st.metas.(right_meta).Term.kept)
                  || right_meta > left_meta)
               (* A sealed local signature must solve its own holes before
                  checking the body. Prefer an existing outer unknown as the
                  representative, leaving its enclosing check responsible. *)
               || left_meta < st.signature_mark
                  && right_meta >= st.signature_mark
                  && not st.metas.(right_meta).Term.kept
             then
               assign st level right_meta right_spine (Eval.force st left)
               || assign st level left_meta left_spine (Eval.force st right)
             else
               assign st level left_meta left_spine (Eval.force st right)
               || assign st level right_meta right_spine (Eval.force st left))
        then (
          (* [?F Γ (f Γ z) = ?A Γ]. A clause call permanently stuck on z
             cannot lose it. Prune the offending argument before later
             instantiations replace z with matchable constructors. *)
          let restrict meta spine prefix other =
            match spine with
            | Term.EApp arg :: rest
              when (not st.metas.(meta).Term.kept)
                   && not st.metas.(meta).Term.frozen -> (
                let arg = Eval.force_operand st arg in
                match Eval.observed st (Eval.force st arg) with
                | Term.VBlocked
                    ( fn,
                      Term.EApp { Term.operand_raw = Term.VRigid (z, []) }
                      :: args,
                      blocker )
                  when blocker = Term.rigid && clause_neutral st fn
                       && (not (Eval.rewriting_active st))
                       && z < max_polarity_arguments
                       && Rename.full_context z (Eval.observed_spine st rest)
                       && nonvariant_arguments st fn land (1 lsl z) = 0
                       && same_spine st level rest args
                       && same_spine st level rest prefix ->
                    prune_neutral_arguments st level meta spine other
                | _ -> ())
            | _ -> ()
          in
          restrict left_meta left_spine right_spine right;
          restrict right_meta right_spine left_spine left;
          (* Distinct heads applied to linear variable spines can only
             agree through their shared variables. Restrict ordinary
             holes on either side, leaving generalized families intact.
             Retry after dropping arguments so that [?P Γ x = ?B Γ]
             can solve the family before a later use fixes [?B Γ] to
             [?P Γ y]. Each restriction shortens an ordinary spine. *)
          let before = st.solved in
          let writable m =
            (not st.metas.(m).Term.frozen)
            && not (contains st m st.preserved_meta_scopes)
          in
          let ordinary m = not st.metas.(m).Term.kept in
          (if
             (ordinary left_meta || ordinary right_meta)
             && writable left_meta && writable right_meta
             && st.operand_capture = None
             && not (Eval.rewriting_active st)
           then
             match
               ( argument_heads st [] 0 true left_spine,
                 argument_heads st [] 0 true right_spine )
             with
             | Variables (l, xs, true), Variables (r, ys, true) ->
                 if ordinary left_meta then
                   narrow st left_meta l xs (stack_ fun x -> contains st x ys);
                 if ordinary right_meta then
                   narrow st right_meta r ys (stack_ fun y -> contains st y xs)
                   [@nontail]
             | _ -> ());
          if st.solved <> before then unify st Solve level left right
          else postpone st Solve level left right)
    (* A frozen generalized variable is rigid. Compare a record with
       it field by field, as for an ordinary variable, without solving
       the parameter or assigning through a projection. *)
    | (Term.VFlex (meta, _) as parameter), Term.VCon (constructor, fields)
      when can_solve mode && st.metas.(meta).Term.frozen
           && st.metas.(meta).Term.kept
           && Term.eta_record st
                (Term.constructor_info st constructor).Term.datatype ->
        unify_eta st mode level constructor fields parameter false
    | Term.VCon (constructor, fields), (Term.VFlex (meta, _) as parameter)
      when can_solve mode && st.metas.(meta).Term.frozen
           && st.metas.(meta).Term.kept
           && Term.eta_record st
                (Term.constructor_info st constructor).Term.datatype ->
        unify_eta st mode level constructor fields parameter true
    | Term.VFlex (meta, spine), other ->
        if not (can_solve mode) then raise Term.Mismatch;
        solve st level meta spine other left right
    | other, Term.VFlex (meta, spine) ->
        if not (can_solve mode) then raise Term.Mismatch;
        solve st level meta spine other left right
    | left, right
      when interval_expression st left || interval_expression st right ->
        unify_interval st mode level left right
    (* Solve a whole path before record eta splits its fields.
       Point constructors also determine lines, including constant
       edges of a cube. The trial must discharge both endpoints. *)
    | Term.VBlocked (id, blocked, _), (Term.VCon _ as rhs)
    | (Term.VCon _ as rhs), Term.VBlocked (id, blocked, _)
      when st.faces.path >= 0 && path_application st id && can_solve mode
           && assign_path st level blocked rhs ->
        ()
    | Term.VCon (constructor, fields), other
      when Term.eta_record st
             (Term.constructor_info st constructor).Term.datatype ->
        unify_eta st mode level constructor fields other true
    | other, Term.VCon (constructor, fields)
      when Term.eta_record st
             (Term.constructor_info st constructor).Term.datatype ->
        unify_eta st mode level constructor fields other false
    (* A path can be the constant line at a call stuck on a variable,
       or the image of a path whose recursive clauses are still pending. *)
    | Term.VBlocked (id, blocked, _), (Term.VBlocked (_, _, blocker) as rhs)
      when st.faces.path >= 0 && path_application st id && can_solve mode
           && assign_blocked_path st level blocked blocker right rhs ->
        ()
    | (Term.VBlocked (_, _, blocker) as rhs), Term.VBlocked (id, blocked, _)
      when st.faces.path >= 0 && path_application st id && can_solve mode
           && assign_blocked_path st level blocked blocker left rhs ->
        ()
    (* Agda's [bothAbsurd]. Function comparison already compares the
       domains and applies the two helpers to a fresh variable. Only
       calls stuck on checked absurd clauses can ignore their spines. *)
    | Term.VBlocked (a, _, x), Term.VBlocked (b, _, y)
      when x = Term.rigid && y = Term.rigid && checked_absurd st a
           && checked_absurd st b ->
        ()
    | ( Term.VBlocked (left_id, left_spine, left_blocker),
        Term.VBlocked (right_id, right_spine, right_blocker) )
      when left_id = right_id ->
        (* A function declared ahead of its clauses is neutral until they
           arrive. Upstream does not block on missing clauses, so it
           compares two calls stuck on them by their arguments, also when
           the clauses are another function's, as [fresh ?x (fromList rs)]
           while [fromList] is being defined. *)
        let left_fixed = fixed_for_spine st left_blocker
        and right_fixed = fixed_for_spine st right_blocker in
        if left_fixed && right_fixed then (
          if
            not
              (st.faces.hcomp >= 0 && left_blocker = Term.rigid
             && right_blocker = Term.rigid
              && same_split_images st mode level left_id left_spine right_spine
              )
          then unify_stuck_spines st mode level left_id left_spine right_spine)
        else if
          (* One side waits for a metavariable, the other is stuck for
             good. Upstream [useInjectivity] compares the arguments when no
             clause can return the same head, and otherwise inverts. *)
          can_solve mode
          &&
          if right_fixed then
            use_injectivity st level left_id left_spine left_blocker right
          else if left_fixed then
            use_injectivity st level left_id right_spine right_blocker left
          else false
        then ()
        else if
          (left_fixed <> right_fixed && blocked_read st left_spine right_spine)
          || not (same_spine st level left_spine right_spine)
        then postpone st mode level left right
    | ( Term.VBlocked (id, blocked, _),
        ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs) )
    | ( ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs),
        Term.VBlocked (id, blocked, _) )
      when path_application st id && can_solve mode
           && assign_path st level blocked rhs ->
        ()
    | Term.VBlocked (id, spine, blocker), other
      when settled st blocker <> Term.rigid ->
        if
          not
            (can_solve mode
            && (invert_successor_sum st level id spine other
               || use_injectivity st level id spine blocker other))
        then postpone st mode level left right
    | other, Term.VBlocked (id, spine, blocker)
      when settled st blocker <> Term.rigid ->
        if
          not
            (can_solve mode
            && (invert_successor_sum st level id spine other
               || use_injectivity st level id spine blocker other))
        then postpone st mode level left right
    | ( Term.VBlocked (fn, Term.EApp arg :: prefix, blocker),
        Term.VDef (comp, (Term.EApp base :: _ as result)) )
    | ( Term.VDef (comp, (Term.EApp base :: _ as result)),
        Term.VBlocked (fn, Term.EApp arg :: prefix, blocker) )
      when blocker = Term.rigid && st.faces.path >= 0
           && (match (Term.global st comp).Term.definition with
              | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) ->
                  true
              | _ -> false)
           && st.operand_capture = None
           && not (Eval.rewriting_active st) ->
        let arg = Eval.force_operand st arg in
        let base = Eval.force_operand st base in
        let transport =
          match base with
          | Term.VDef (id, _) -> id
          | Term.VCon _ when st.faces.transport >= 0 -> st.faces.transport
          | _ -> raise Term.Mismatch
        in
        compare_split_comp st mode level fn prefix arg comp transport result
    | Term.VDef (id, spine), ((Term.VRigid _ | Term.VDef _) as other)
      when st.faces.path >= 0 && glue_eta st mode level id spine other ->
        ()
    | ((Term.VRigid _ | Term.VDef _) as other), Term.VDef (id, spine)
      when st.faces.path >= 0 && glue_eta st mode level id spine other ->
        ()
    | Term.VDef (left, left_spine), Term.VDef (right, right_spine) ->
        if left <> right then
          if path_application st left || path_application st right then
            unify_path st mode level left left_spine right right_spine
          else
            unify_partial_functions st mode level left left_spine right
              right_spine
        else if partial_element st left left_spine then
          unify_on_faces st mode level left left_spine
            (Term.VDef (right, right_spine))
        else if left <> Term.erased && awaits_argument st left then
          if compare_partial_spine st mode level left_spine right_spine then ()
          else
            (* Upstream compares terms of a function type by eta, so a
               partial application unfolds once both sides are applied; its
               arguments are not compared one by one. *)
            let fresh = Term.VRigid (level, []) in
            unify st mode (level + 1)
              (Eval.apply st (Term.VDef (left, left_spine)) fresh)
              (Eval.apply st (Term.VDef (right, right_spine)) fresh)
        else if left <> Term.erased then
          match (Term.global st left).Term.definition with
          | Term.Datatype _ when projected_family st mode left_spine right_spine
            ->
              ()
          | Term.Primitive (Term.Kan (Term.Transport, _))
            when st.faces.path >= 0 && st.operand_capture = None
                 && not (Eval.rewriting_active st) ->
              unify_transport st mode level 0 left_spine right_spine
          | Term.Primitive Term.Path_apply -> (
              (* Eta can represent [p @ i @ j] as [(p @ i) j]. Expose the
                 shorter spine's outer path application to align the two. *)
              match List.compare_lengths left_spine right_spine with
              | 0 -> unify_spine st mode level left_spine right_spine
              | n when n < 0 ->
                  unify st mode level
                    (path_unfold st left_spine)
                    (Term.VDef (right, right_spine))
              | _ ->
                  unify st mode level
                    (Term.VDef (left, left_spine))
                    (path_unfold st right_spine))
          | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
            when st.operand_capture = None && not (Eval.rewriting_active st) ->
              unify_composition st mode level names.Term.endpoints left_spine
                right_spine
          | Term.Primitive (Term.Kan ((Term.Glue _ | Term.Unglue _), _))
            when (match mode with Solve -> true | _ -> false)
                 && trial ~commit:true st (fun () ->
                        unify_spine st Solve level left_spine right_spine)
                    = Fits ->
              ()
          | Term.Primitive (Term.Kan (Term.Glue _, names)) -> (
              (* The first six arguments are exactly the Glue type. Only
                 the section lives on its face. Check the image everywhere. *)
              match (left_spine, right_spine) with
              | ( Term.EApp image
                  :: Term.EApp side
                  :: (Term.EApp _ :: Term.EApp _
                      :: Term.EApp face
                      :: [ _; _; _ ] as prefix),
                  Term.EApp other
                  :: Term.EApp side'
                  :: ([ _; _; _; _; _; _ ] as prefix') ) ->
                  let image = Eval.force_operand st image in
                  let side = Eval.force_operand st side in
                  let face = Eval.force_operand st face in
                  let other = Eval.force_operand st other in
                  let side' = Eval.force_operand st side' in
                  unify_glue st mode level names.Term.endpoints prefix prefix';
                  let flexible value =
                    match Eval.force st value with
                    | Term.VFlex _ -> true
                    | _ -> false
                  in
                  let whole =
                    can_solve mode && (flexible side || flexible side')
                  in
                  (match if whole then None else face_maps st face with
                  | None -> unify st mode level side side'
                  | Some maps ->
                      compare_faces st names.endpoints level maps side side'
                        (fun _ l r -> unify st mode level l r));
                  unify st mode level image other
              | _ -> unify_spine st mode level left_spine right_spine)
          | Term.Primitive (Term.Kan (Term.Unglue _, names)) -> (
              match (left_spine, right_spine) with
              | ( Term.EApp x :: ([ _; _; _; _; _; _ ] as prefix),
                  Term.EApp y :: ([ _; _; _; _; _; _ ] as prefix') ) ->
                  let x = Eval.force_operand st x in
                  let y = Eval.force_operand st y in
                  unify_glue st mode level names.Term.endpoints prefix prefix';
                  unify st mode level x y
              | _ -> unify_spine st mode level left_spine right_spine)
          | Term.Primitive (Term.Kan (Term.Glue_type _, names)) ->
              unify_glue st mode level names.Term.endpoints left_spine
                right_spine
          | _ -> unify_spine st mode level left_spine right_spine
        else reuse_erased_evidence st mode level left_spine right_spine
    | Term.VDef (id, spine), (Term.VCon _ as constructor)
    | (Term.VCon _ as constructor), Term.VDef (id, spine)
      when id >= 0 && awaits_argument st id ->
        unify_constructor_function st mode level id spine constructor
    | Term.VDef (id, _), (Term.VRigid _ | Term.VBlocked _)
    | (Term.VRigid _ | Term.VBlocked _), Term.VDef (id, _)
      when awaits_argument st id -> (
        (* A checked function stays a [VDef] only while it lacks arguments,
           so both sides are functions: compare them by eta. *)
        let fresh = Term.VRigid (level, []) in
        (* When a definition applies an unknown path to the reversed
           coordinate, keep both endpoints of the opposing neutral path.
           An ordinary application would lose them when the solution
           is checked at the two faces. *)
        let at_neutral fn args neutral applied =
          match Eval.force st applied with
          | Term.VBlocked (op, Term.EApp point :: _, _)
            when let point = Eval.force_operand st point in
                 op = st.faces.path_elim && can_solve mode
                 &&
                 match Eval.interval_view st (Eval.force st point) with
                 | Eval.Interval_complement _ -> true
                 | _ -> false -> (
              match applied_type st (Term.global st fn) args with
              | Term.VDef
                  ( p,
                    [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp l ]
                  )
                when p = st.faces.path ->
                  let y = Eval.force_operand st y in
                  let x = Eval.force_operand st x in
                  let family = Eval.force_operand st family in
                  let l = Eval.force_operand st l in
                  Eval.apply_global st op [ l; family; x; y; neutral; fresh ]
              | _ -> Eval.apply st neutral fresh)
          | _ -> Eval.apply st neutral fresh
        in
        match (left, right) with
        | Term.VDef (fn, args), Term.VRigid _ ->
            let body = Eval.apply st left fresh in
            unify st mode (level + 1) body (at_neutral fn args right body)
        | Term.VRigid _, Term.VDef (fn, args) ->
            let body = Eval.apply st right fresh in
            unify st mode (level + 1) (at_neutral fn args left body) body
        | _ ->
            unify st mode (level + 1) (Eval.apply st left fresh)
              (Eval.apply st right fresh))
    | Term.VDef (id, spine), _ when partial_element st id spine ->
        unify_on_faces st mode level id spine right
    | _, Term.VDef (id, spine) when partial_element st id spine ->
        unify_on_faces st mode level id spine left
    | Term.VDef (id, spine), other when path_application st id ->
        unify st mode level (path_unfold st spine) other
    | other, Term.VDef (id, spine) when path_application st id ->
        unify st mode level other (path_unfold st spine)
    | _ -> raise Term.Mismatch);
    st.depth <- st.depth - 1)

(* Compare the unreduced application before ordinary conversion. Any
   delay or disagreement, including in the final read-only check of the
   images, restores all assignments before falling back. *)
and lossy_compare st level left right =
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
           && not (may_be_projection_like st id) ->
        trial ~commit:true st (fun () ->
            let before = st.postponed and solved = st.solved in
            let metas = st.meta_count in
            unify_stuck_spines st Solve level id xs ys;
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
                unify_argument st Solve level q.left q.right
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
                    && forwarded_path st xs a && forwarded_path st ys b)
              && nonvariant_arguments st id = 0
            then ()
            else
              (* This check cannot solve. Keep completed lambda reads local
                 to the trial, including any mode-dependent comparison. *)
              unify st (inspect st) level a b [@nontail])
        = Fits
    | Term.VFlex (m, sp), (Term.VCall _ as v)
    | (Term.VCall _ as v), Term.VFlex (m, sp) ->
        assign st level m sp v
    | _ -> false
  in
  st.depth <- st.depth - 1;
  result

and unify_lambdas st (mode @ local) level a left b right =
  let fresh =
    if a.Term.irrelevant && b.Term.irrelevant then Term.VDef (Term.erased, [])
    else Term.VRigid (level, [])
  in
  unify st mode (level + 1)
    (Eval.instantiate st left fresh)
    (Eval.instantiate st right fresh)

(* Preserve the order of [unify_spine], including its projection checks.
   The family is the only operand whose comparison may be discharged
   syntactically. Its level, face and base still use the current mode. *)
and unify_transport st (mode @ local) level projections left right =
  match (Eval.observed_spine st left, Eval.observed_spine st right) with
  | Term.EProj (i, _) :: ls, Term.EProj (j, _) :: rs when i = j ->
      unify_transport st mode level (projections + 1) ls rs
  | ( [
        Term.EApp base;
        Term.EApp face;
        Term.EApp { Term.operand_raw = Term.VLam (x, l) as family };
        Term.EApp u;
      ],
      [
        Term.EApp base';
        Term.EApp face';
        Term.EApp { Term.operand_raw = Term.VLam (y, r) as family' };
        Term.EApp u';
      ] ) ->
      let base = Eval.force_operand st base in
      let face = Eval.force_operand st face in
      let u = Eval.force_operand st u in
      let base' = Eval.force_operand st base' in
      let face' = Eval.force_operand st face' in
      let u' = Eval.force_operand st u' in
      unify st mode level u u';
      if
        not
          (family == family'
          || (not (x.Term.irrelevant || y.Term.irrelevant))
             && x.erased = y.erased
             && x.visibility = y.visibility
             && st.Term.depth < st.max_depth
             && same_transport_line st level ~nested:(projections >= 2) l r)
      then unify st mode level family family';
      unify st mode level face face';
      unify st mode level base base'
  | _ -> unify_spine st mode level left right

(* A system [primPOr i j u v] that is not applied to a proof: a partial
   element of [PartialP (i ∨ j) A]. *)
and partial_element st id spine =
  match spine with
  | [ _; _; _; _; _; _ ] -> (
      match (Term.global st id).Term.definition with
      | Term.Primitive (Term.Partial_union _) -> true
      | _ -> false)
  | _ -> false

(* Upstream compares partial elements only where their formula holds
   ([compareTermOnFace]). The formula of [primPOr i j u v] is [i ∨ j]. For
   every assignment of endpoints to variables that makes a conjunction of
   [i] or of [j] true, both sides must agree there. The system reduces to
   [u] or [v] when the assignment makes its face [i1]; a face that keeps an
   atom which is no variable leaves it stuck. Each side is applied to the
   canonical proof, which an irrelevant argument cannot inspect. A face that
   waits for a metavariable is compared once it is solved. *)
and unify_on_faces st (mode @ local) level id spine other =
  let names =
    match (Term.global st id).Term.definition with
    | Term.Primitive (Term.Partial_union names) -> names
    | _ -> raise (Term.Internal "partial element")
  in
  let system = Term.VDef (id, spine) in
  match Eval.arguments_of st spine with
  | [ _; left_face; right_face; _; _; _ ] -> (
      match (face_maps st left_face, face_maps st right_face) with
      | Some left_maps, Some right_maps ->
          compare_faces st names level (left_maps @ right_maps) other system
            (fun _ left right -> unify st mode level left right)
          [@nontail]
      | _ -> postpone st mode level system other)
  | _ -> raise (Term.Internal "partial element")

(* The assignments of endpoints to variables that make an interval value
   [i1]: one for each conjunction of its normal form whose variables are
   consistent. As in upstream's [forallFaceMaps], an atom that is no
   variable stays an assumption of its conjunction and assigns nothing.
   [None] when an atom waits for a metavariable. *)
and face_maps st value =
  let form = interval_form st value in
  if List.exists (List.exists (fun (atom, _) -> interval_blocked st atom)) form
  then None
  else
    Some (List.filter_map (fun clause -> face_assignment st Fun.id clause) form)

(* [value] with the variables of [map] replaced by their endpoints. *)
and substitute_faces st names level map value =
  match map with
  | [] -> value
  | _ -> (
      let read value =
        let env = face_environment names level map in
        Eval.eval st env (Eval.quote st level value)
      in
      if
        st.Term.operand_capture <> None
        || Eval.rewriting_active st
        || not (expensive_face st)
      then read value
      else
        match projected_face st names level map value with
        | This projected -> read projected
        | Null -> (
            let branch = face_branch st names level map value in
            match
              restrict_face_operand st ~nested:false names level map branch
            with
            | Some restricted -> restricted
            | None -> read branch))

(* Agda maps a split on a higher inductive type over composition.
   Require the last argument to be the scrutinee, with no refinement
   of indices, and the motive to be constant in that argument. *)
and split_target st entry prefix source base =
  let arity = List.length prefix in
  let rec split n = function
    | Term.Bind rest when n > 0 ->
        Term.tick st;
        split (n - 1) rest
    | Term.Bind (Term.Split { slot; data; branches; index_refinements = None })
      when n = 0 && data = source && slot = arity ->
        branches
    | _ -> raise Term.Mismatch
  in
  (match (entry.Term.definition, (Term.global st source).Term.definition) with
  | ( Term.Function { Term.tree = Some tree; _ },
      Term.Datatype
        {
          Term.defined = true;
          Term.record = false;
          Term.indices = 0;
          Term.constructors;
          _;
        } )
    when not (entry.sealed || (Term.global st source).Term.sealed) ->
      let branches = split arity tree in
      if not (Eval.has_path_branch st constructors branches 0) then
        raise Term.Mismatch
  | _ -> raise Term.Mismatch);
  match applied_type st entry prefix with
  | Term.VPi (_, Term.VDef (data, _), body)
    when data = source && not (Term.free_in 0 body.Term.body) ->
      Eval.force st (Eval.instantiate st body base)
  | _ -> raise Term.Mismatch

and map_sides st map sides =
  let ( <@> ) = Eval.Build.( <@> ) in
  let builder = Eval.Build.create () in
  let f = Eval.Build.capture builder map in
  let u = Eval.Build.capture builder sides in
  let term =
    Eval.Build.lambda "i"
      (fun i ->
        Eval.Build.lambda ~irrelevant:true "o" (fun o -> f <@> (u <@> i <@> o)))
      0
  in
  Eval.eval st (Eval.Build.environment builder) term

(* Compare the two images only after fixing the same function
   parameters, source carrier and extent. The target need not be
   a closed type when the same map is used on both sides. *)
and same_split_images st (mode @ local) level fn left right =
  match (left, right) with
  | Term.EApp arg :: prefix, Term.EApp arg' :: args -> (
      let arg = Eval.force_operand st arg in
      let arg' = Eval.force_operand st arg' in
      match (Eval.force st arg, Eval.force st arg') with
      | ( Term.VDef
            ( op,
              [
                Term.EApp base;
                Term.EApp sides;
                Term.EApp face;
                Term.EApp ty;
                Term.EApp l;
              ] ),
          Term.VDef
            ( op',
              [
                Term.EApp other;
                Term.EApp walls;
                Term.EApp extent;
                Term.EApp carrier;
                Term.EApp u;
              ] ) )
        when op = op' && st.Term.faces.hcomp = op && st.operand_capture = None
             && not (Eval.rewriting_active st) -> (
          let base = Eval.force_operand st base in
          let sides = Eval.force_operand st sides in
          let face = Eval.force_operand st face in
          let ty = Eval.force_operand st ty in
          let l = Eval.force_operand st l in
          let other = Eval.force_operand st other in
          let walls = Eval.force_operand st walls in
          let extent = Eval.force_operand st extent in
          let carrier = Eval.force_operand st carrier in
          let u = Eval.force_operand st u in
          match (Term.global st op).Term.definition with
          | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)) -> (
              let compare () =
                let source =
                  match Eval.force st ty with
                  | Term.VDef (source, _) -> source
                  | _ -> raise Term.Mismatch
                in
                ignore (split_target st (Term.global st fn) prefix source base);
                unify_spine st mode level prefix args;
                unify st mode level l u;
                unify st mode level ty carrier;
                unify st mode level face extent;
                let map = Term.VDef (fn, prefix) in
                unify_composition_system st mode level names.Term.endpoints face
                  (map_sides st map sides) (map_sides st map walls)
                  (Eval.apply st map base) (Eval.apply st map other)
              in
              match trial ~commit:true st compare with
              | Fits -> true
              | Different -> false
              | Waits ->
                  postpone st mode level
                    (Term.VBlocked (fn, left, Term.rigid))
                    (Term.VBlocked (fn, right, Term.rigid));
                  true)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* For a constant motive Agda maps the split over the sides and
   base using primComp. For an eta record or a nonindexed datatype,
   reconstruct that clause only against its expanded hcomp. The
   transport of a point constructor can already have reduced. *)
and compare_split_comp st (mode @ local) level fn prefix arg comp transport
    result =
  let entry = Term.global st fn in
  let names =
    match
      ( (Term.global st comp).Term.definition,
        (Term.global st transport).Term.definition )
    with
    | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
        Term.Primitive (Term.Kan (Term.Transport, other)) )
      when names = other ->
        names
    | _ -> raise Term.Mismatch
  in
  let source, face, sides, base =
    match Eval.observed st (Eval.force st arg) with
    | Term.VDef
        ( op,
          [
            Term.EApp base;
            Term.EApp sides;
            Term.EApp face;
            Term.EApp { Term.operand_raw = Term.VDef (source, _) };
            _;
          ] )
      when op = comp ->
        let base = Eval.force_operand st base in
        let sides = Eval.force_operand st sides in
        let face = Eval.force_operand st face in
        (source, face, sides, base)
    | _ -> raise Term.Mismatch
  in
  let target = split_target st entry prefix source base in
  let universe =
    match target with
    | Term.VDef (id, args)
      when (not (Term.global st id).Term.sealed)
           && (Term.eta_record st id
              ||
              match (Term.global st id).Term.definition with
              | Term.Datatype
                  {
                    Term.defined = true;
                    Term.indices = 0;
                    Term.record = false;
                    _;
                  } ->
                  true
              | _ -> false) -> (
        match applied_type st (Term.global st id) args with
        | Term.VSort (Term.VUniverse u) -> u
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch
  in
  let constant v =
    Term.VLam
      ( Term.explicit "i",
        { Term.env = [ { Term.operand_raw = v } ]; Term.body = Term.Var 1 } )
  in
  let map = Term.VDef (fn, prefix) in
  let mapped = map_sides st map sides in
  match
    Eval.heterogeneous_composition st ~transport ~composition:comp names
      (constant universe) (constant target) face mapped (Eval.apply st map base)
      []
  with
  | Term.VDef (id, rhs) when id = comp -> (
      match (result, rhs) with
      | ( Term.EApp base
          :: Term.EApp sides
          :: (Term.EApp face :: [ _; _ ] as prefix),
          Term.EApp other
          :: Term.EApp sides'
          :: (Term.EApp _ :: [ _; _ ] as prefix') ) ->
          let base = Eval.force_operand st base in
          let sides = Eval.force_operand st sides in
          let face = Eval.force_operand st face in
          let other = Eval.force_operand st other in
          let sides' = Eval.force_operand st sides' in
          unify_spine st mode level prefix prefix';
          unify_composition_system st mode level names.Term.endpoints face sides
            sides' base other
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* A composition system supplies a partial element at every interval
   point. Compare its images on the common face after checking the
   carrier, extent and base. The mapped element rule produces closed
   datatype targets. A path composition also needs both endpoint
   faces. Keep ordinary spine comparison elsewhere. Opening
   nested systems over parameterized carriers can duplicate the entire
   surrounding environment at every face. *)
and unify_composition st (mode @ local) level names left right =
  match (Eval.observed_spine st left, Eval.observed_spine st right) with
  | ( Term.EApp base
      :: Term.EApp sides
      :: (Term.EApp face
          :: [ Term.EApp { Term.operand_raw = Term.VDef (id, []) }; _ ] as
          prefix),
      Term.EApp other
      :: Term.EApp sides'
      :: (Term.EApp _
          :: [ Term.EApp { Term.operand_raw = Term.VDef (id', []) }; _ ] as
          prefix') )
    when id = id'
         &&
         match (Term.global st id).Term.definition with
         | Term.Datatype info ->
             info.Term.defined && (not info.record) && info.parameters = 0
             && info.indices = 0
         | _ -> false ->
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let face = Eval.force_operand st face in
      let other = Eval.force_operand st other in
      let sides' = Eval.force_operand st sides' in
      unify_spine st mode level prefix prefix';
      unify_composition_system st mode level names face sides sides' base other
  | ( Term.EApp base
      :: Term.EApp sides
      :: (Term.EApp face
          :: [ Term.EApp { Term.operand_raw = Term.VDef (id, _) }; _ ] as prefix),
      Term.EApp other
      :: Term.EApp sides'
      :: (Term.EApp _
          :: [ Term.EApp { Term.operand_raw = Term.VDef (id', _) }; _ ] as
          prefix') )
    when id = st.Term.faces.path && id' = id ->
      let base = Eval.force_operand st base in
      let sides = Eval.force_operand st sides in
      let face = Eval.force_operand st face in
      let other = Eval.force_operand st other in
      let sides' = Eval.force_operand st sides' in
      unify_spine st mode level prefix prefix';
      unify_composition_system st mode level names face sides sides' base other
  | _ -> unify_spine st mode level left right

and unify_composition_system st (mode @ local) level names face sides sides'
    base other =
  let flexible value =
    match Eval.force st value with Term.VFlex _ -> true | _ -> false
  in
  (match
     if flexible sides || flexible sides' then None else face_maps st face
   with
  | None -> unify st mode level sides sides'
  | Some maps ->
      let at u = Eval.apply st u (Term.VRigid (level, [])) in
      compare_faces st names (level + 1) maps (at sides) (at sides')
        (fun _ a b -> unify st mode (level + 1) a b));
  unify st mode level base other

(* The carrier and face of Glue are ordinary arguments. The side type
   and equivalence are both partial elements over that same face. In
   particular a projection of a system can compute on each face even
   when the system itself is stuck at a generic point. *)
and unify_glue st (mode @ local) level names left right =
  match (left, right) with
  | ( Term.EApp equiv
      :: Term.EApp side
      :: (Term.EApp face :: [ _; _; _ ] as prefix),
      Term.EApp equiv'
      :: Term.EApp side'
      :: (Term.EApp _ :: [ _; _; _ ] as prefix') ) -> (
      let equiv = Eval.force_operand st equiv in
      let side = Eval.force_operand st side in
      let face = Eval.force_operand st face in
      let equiv' = Eval.force_operand st equiv' in
      let side' = Eval.force_operand st side' in
      unify_spine st mode level prefix prefix';
      (* A missing partial argument can be inferred as a whole. Applying
         it to an erased proof first would lose that pattern solution.
         Four lambdas are already rigid here. Keep inspecting their
         images in the original mode so a nested effect still requests
         replay, even on the last face. *)
      let flexible value =
        match Eval.force st value with Term.VFlex _ -> true | _ -> false
      in
      let whole =
        match (side, side', equiv, equiv') with
        | Term.VLam _, Term.VLam _, Term.VLam _, Term.VLam _ -> false
        | _ ->
            can_solve mode
            && (flexible side || flexible side' || flexible equiv
              || flexible equiv')
      in
      match if whole then None else face_maps st face with
      | None ->
          unify st mode level side side';
          unify st mode level equiv equiv'
      | Some maps ->
          let rec walk = function
            | [] -> ()
            | map :: rest ->
                let at value =
                  match glue_field st names level map value with
                  | This result -> result
                  | Null ->
                      Eval.apply st
                        (substitute_faces st names level map value)
                        (Term.VDef (Term.erased, []))
                in
                unify st mode level (at side) (at side');
                unify st mode level (at equiv) (at equiv');
                walk rest
          in
          walk maps [@nontail])
  | _ -> unify_spine st mode level left right

(* Reconstructing a Glue element from its image is eta only when
   the given side agrees with that element on the whole extent. *)
and glue_eta st (mode @ local) level id spine other =
  match spine with
  | Term.EApp image
    :: Term.EApp side
    :: (Term.EApp _ :: Term.EApp _ :: Term.EApp face :: [ _; _; _ ] as prefix)
    -> (
      let image = Eval.force_operand st image in
      let side = Eval.force_operand st side in
      let face = Eval.force_operand st face in
      match (Term.global st id).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue _, names)) -> (
          match Eval.force st image with
          | Term.VDef (head, Term.EApp element :: arguments)
            when let element = Eval.force_operand st element in
                 (match (Term.global st head).Term.definition with
                 | Term.Primitive (Term.Kan (Term.Unglue { glue; _ }, _)) ->
                     glue = id
                 | _ -> false)
                 && same_spine st level prefix arguments
                 && same st level element other -> (
              let element = Eval.force_operand st element in
              match face_maps st face with
              | None -> false
              | Some maps ->
                  List.for_all
                    (fun map ->
                      let at =
                        substitute_faces st names.Term.endpoints level map
                      in
                      same st level
                        (Eval.apply st (at side) (Term.VDef (Term.erased, [])))
                        (at element))
                    maps)
          | Term.VDef (composition, _) -> (
              match other with
              | Term.VDef
                  ( transport,
                    [
                      Term.EApp base;
                      Term.EApp psi;
                      Term.EApp family;
                      Term.EApp _;
                    ] )
                when (Term.global st transport).Term.definition
                     = Term.Primitive (Term.Kan (Term.Transport, names))
                     && (Term.global st composition).Term.definition
                        = Term.Primitive
                            (Term.Kan (Term.Homogeneous_composition, names))
                -> (
                  let base = Eval.force_operand st base in
                  let psi = Eval.force_operand st psi in
                  let family = Eval.force_operand st family in
                  let commit = can_solve mode in
                  let mode = if commit then Solve else Read in
                  match
                    trial ~commit st (fun () ->
                        compare_glue_transport st mode level names transport
                          composition family psi base prefix side image)
                  with
                  | Fits -> true
                  | Different -> false
                  | Waits ->
                      postpone st mode level (Term.VDef (id, spine)) other;
                      true)
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Agda's [doGlueKanOp] in eliminated position. When the uniform face
   is exactly the extent and the final face is its two endpoints, the
   partial fibre is total or empty on each final face. Compare the two
   compositions there without constructing an open fibre extension. *)
and compare_glue_transport st (mode @ local) level names transport composition
    family psi base prefix side image =
  let endpoints = names.Term.endpoints in
  let zero = Term.VDef (endpoints.Term.zero, [])
  and one = Term.VDef (endpoints.one, []) in
  let fresh = Term.VRigid (level, []) in
  let proof = Term.VDef (Term.erased, []) in
  let check left right = unify st Read level left right in
  let kit, la, lt, a, phi, t, e =
    match Eval.force st (Eval.apply st family fresh) with
    | Term.VDef
        ( head,
          [
            Term.EApp e;
            Term.EApp t;
            Term.EApp phi;
            Term.EApp a;
            Term.EApp lt;
            Term.EApp la;
          ] ) -> (
        let e = Eval.force_operand st e in
        let t = Eval.force_operand st t in
        let phi = Eval.force_operand st phi in
        let a = Eval.force_operand st a in
        let lt = Eval.force_operand st lt in
        let la = Eval.force_operand st la in
        match (Term.global st head).Term.definition with
        | Term.Primitive (Term.Kan (Term.Glue_type kit, _)) ->
            (kit, la, lt, a, phi, t, e)
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch
  in
  (match Eval.uniform_face st names level phi with
  | None -> raise Term.Mismatch
  | Some extent -> check extent psi);
  let at point value =
    substitute_faces st endpoints (level + 1) [ (level, point) ] value
  in
  check (at false phi) one;
  let boundary =
    Eval.apply_global st endpoints.max
      [ psi; Eval.apply_global st names.negation [ psi ] ]
  in
  check (at true phi) boundary;
  let target =
    List.map
      (fun v -> Term.EApp { Term.operand_raw = at true v })
      [ e; t; phi; a; lt; la ]
  in
  unify_glue st Read level endpoints prefix target;
  let hcomp value =
    match Eval.force st value with
    | Term.VDef
        ( id,
          [
            Term.EApp x;
            Term.EApp u;
            Term.EApp face;
            Term.EApp carrier;
            Term.EApp l;
          ] )
      when id = composition ->
        let x = Eval.force_operand st x in
        let u = Eval.force_operand st u in
        let face = Eval.force_operand st face in
        let carrier = Eval.force_operand st carrier in
        let l = Eval.force_operand st l in
        unify st mode level l (at true la);
        check carrier (at true a);
        check face boundary;
        (u, x)
    | _ -> raise Term.Mismatch
  in
  let outer, inner = hcomp image in
  let system, start = hcomp inner in
  let env =
    List.init level (fun i ->
        { Term.operand_raw = Term.VRigid (level - i - 1, []) })
  in
  let forward r value =
    let line body =
      let family =
        Term.VLam
          ( Term.explicit "j",
            { Term.env; Term.body = Eval.quote st (level + 1) body } )
      in
      Term.VLam
        ( Term.explicit "j",
          {
            Term.env =
              [ { Term.operand_raw = family }; { Term.operand_raw = r } ];
            Term.body =
              Term.App
                ( Term.Var 1,
                  Term.App
                    (Term.App (Term.Def endpoints.max, Term.Var 0), Term.Var 2)
                );
          } )
    in
    Eval.apply_global st transport [ line la; line a; r; value ]
  in
  let initial =
    Eval.glue_image st kit.Term.equiv_fun (at false la) (at false lt)
      (at false a) (at false t) (at false e) base
  in
  check start (forward zero initial);
  let maps =
    match face_maps st boundary with
    | Some maps -> maps
    | None -> raise Term.Mismatch
  in
  List.iter
    (fun map ->
      let restrict = substitute_faces st endpoints (level + 1) map in
      let partial u = Eval.apply st (restrict u) proof in
      let wall u = Eval.apply st (Eval.apply st (restrict u) fresh) proof in
      let compare left right = unify st Read (level + 1) left right in
      let result = restrict inner in
      match Eval.interval_endpoint st (Eval.force st (restrict psi)) with
      | Some Term.Interval_one ->
          let current =
            Eval.glue_image st kit.equiv_fun (restrict la) (restrict lt)
              (restrict a) (restrict t) (restrict e) (restrict base)
          in
          compare (wall system) (restrict (forward fresh current));
          compare (partial side) (restrict base);
          compare (wall outer) result
      | Some Term.Interval_zero ->
          compare (wall system) (restrict start);
          let final = partial (at true e) in
          let contract =
            Eval.project st (Eval.project st final 1 kit.snd) 0 kit.proof
          in
          let centre =
            Eval.project st (Eval.apply st contract result) 0 kit.fst
          in
          compare (partial side) (Eval.project st centre 0 kit.fst);
          compare (wall outer)
            (Eval.apply st (Eval.project st centre 1 kit.snd) fresh)
      | _ -> raise Term.Mismatch)
    maps

and path_application st id =
  match (Term.global st id).Term.definition with
  | Term.Primitive Term.Path_apply -> true
  | _ -> false

(* A copattern call at a generic point is stuck on the record. If
   assignment quotes just that call, the resulting lambda will apply the
   definition as an ordinary function even at its two endpoints. Restore
   the eliminator from the declared path type before abstracting the
   point. Use the call's own faces, never those of the proposed solution. *)
and projected_line st x rhs =
  let rec projected = function
    | Term.Bind t -> projected t
    | Term.Copattern { record; _ } -> not (Term.eta_record st record)
    | _ -> false
  in
  match Eval.observed st rhs with
  | Term.VBlocked
      ( fn,
        Term.EApp { Term.operand_raw = Term.VRigid (k, []) as i } :: prefix,
        reason )
    when k = x && reason = Term.rigid && fn >= 0
         && st.Term.faces.path_elim >= 0
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      let entry = Term.global st fn in
      match entry.Term.definition with
      | Term.Function { Term.tree = Some t; _ } when projected t -> (
          match applied_type st entry prefix with
          | Term.VDef (p, ([ _; _; _; _ ] as boundary)) when p = st.faces.path
            ->
              Term.VDef
                ( st.faces.path_elim,
                  Term.EApp { Term.operand_raw = i }
                  :: Term.EApp { Term.operand_raw = Term.VDef (fn, prefix) }
                  :: boundary )
          | _ -> rhs
          | exception Term.Mismatch -> rhs)
      | _ -> rhs)
  | _ -> rhs

(* A fresh line may also abstract over an explicit eta expansion.
   Keep the two fields intact for Rename.invert_fields to check. *)
and path_pair st x value =
  match Eval.observed st value with
  | Term.VCon
      ( con,
        [
          { Term.operand_raw = Term.VRigid (b, [ Term.EProj (1, snd) ]) };
          { Term.operand_raw = Term.VRigid (a, [ Term.EProj (0, fst) ]) };
        ] )
    when a = b && a < x
         && st.Term.call_inference = Term.Unique
         && st.operand_capture = None
         && not (Eval.rewriting_active st) ->
      Term.tick st;
      let data = (Term.constructor_info st con).Term.datatype in
      let info = Term.datatype_info st data in
      Term.eta_record st data && info.defined
      && Array.length info.constructors = 1
      && info.constructors.(0) = con
      && Array.length info.projections = 2
      && info.projections.(0) = fst
      && info.projections.(1) = snd
      && (not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
      && (not (Term.global st data).Term.sealed)
      && (not (Term.global st con).Term.sealed)
      && (not (Term.global st fst).Term.sealed)
      && not (Term.global st snd).Term.sealed
  | _ -> false

and path_spine st x fresh seen = function
  | [] -> if seen then `Pairs else `Variables
  | Term.EApp v :: rest -> (
      let v = Eval.force_operand st v in
      match Eval.force st v with
      | Term.VRigid (k, []) when k < x -> path_spine st x fresh seen rest
      | v when fresh && path_pair st x v -> path_spine st x fresh true rest
      | _ -> `Invalid)
  | _ -> `Invalid

(* In lossy mode the original call can hide the blocker. For a pending
   definition use its forced image, check all faces and replay the entire
   application without further assignments. *)
and assign_blocked_path st level blocked blocker original forced =
  if blocker = Term.rigid then assign_path st level blocked original
  else
    Term.is_undefined blocker
    && st.Term.operand_capture = None
    && (not (Eval.rewriting_active st))
    && assign_path ~pending:true st level blocked forced

(* Solve [?p @ i @ j … = v] by abstracting the right side over
   consecutive fresh interval variables. Keep each path eliminator so
   both faces of each dimension compute after assignment. *)
and assign_path ?(pending = false) st level blocked rhs =
  (* The arms below look through operands of both sides. *)
  let blocked = Eval.observed_spine st blocked in
  let rhs = Eval.observed st rhs in
  let names = st.Term.faces.endpoints in
  (* A cube face can present its square as [?p @ j @ i]. Admit exactly
     the two newest variables in this order. All arguments of [?p] must
     predate both coordinates, just as in the ordinary order. *)
  let transposed =
    pending
    &&
    match blocked with
    | [ Term.EApp i; Term.EApp edge; _; _; _; _ ] -> (
        let force v = Eval.force st (Eval.force_operand st v) in
        match (force i, force edge) with
        | ( Term.VRigid (x, []),
            Term.VBlocked (op, [ Term.EApp j; Term.EApp square; _; _; _; _ ], _)
          )
          when x = level - 2 && path_application st op -> (
            match (force j, force square) with
            | Term.VRigid (y, []), Term.VFlex _ -> y = level - 1
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let check (path, left, right) =
    let solution = Eval.force st path in
    unify st Solve level
      (Eval.apply st solution (Term.VDef (names.Term.zero, [])))
      left;
    unify st Solve level
      (Eval.apply st solution (Term.VDef (names.one, [])))
      right
  in
  let rec collect next points faces = function
    | [ Term.EApp i; Term.EApp path; Term.EApp right; Term.EApp left; _; _ ]
      -> (
        let i = Eval.force_operand st i in
        let path = Eval.force_operand st path in
        let right = Eval.force_operand st right in
        let left = Eval.force_operand st left in
        Term.tick st;
        match Eval.force st i with
        (* Negation is its own inverse. Reflect the last coordinate
           of the candidate, check both endpoints and replay the
           original equation read-only before committing. *)
        | Term.VDef (neg, [ Term.EApp inner ]) as reversed
          when points = [] && faces = [] && st.operand_capture = None
               && (not (Eval.rewriting_active st))
               &&
               match (Term.global st neg).Term.definition with
               | Term.Primitive (Term.Interval_negation ep) ->
                   ep.Term.zero = names.zero && ep.one = names.one
               | _ -> false -> (
            let inner = Eval.force_operand st inner in
            match (Eval.force st inner, Eval.force st path) with
            | (Term.VRigid (x, []) as point), Term.VFlex (meta, args)
              when x = next
                   && List.for_all
                        (function
                          | Term.EApp v -> (
                              let v = Eval.force_operand st v in
                              match Eval.force st v with
                              | Term.VRigid (k, []) -> k < x
                              | _ -> false)
                          | _ -> false)
                        args ->
                trial ~commit:true st (fun () ->
                    let env =
                      List.init level (fun i ->
                          Term.tick st;
                          {
                            Term.operand_raw =
                              (if i = 0 then reversed
                               else Term.VRigid (level - 1 - i, []));
                          })
                    in

                    let candidate =
                      Eval.eval st env (Eval.quote st level rhs)
                    in
                    if
                      not
                        (assign st level meta
                           (Term.EApp { Term.operand_raw = point } :: args)
                           candidate)
                    then raise Term.Mismatch;
                    check (path, left, right);
                    unify st Read level
                      (Eval.apply st (Eval.force st path) reversed)
                      rhs)
                = Fits
            | _ -> false)
        (* When a square solution is checked on its inner faces the
           outer coordinate is no longer the newest variable. A point
           constructor may still determine that edge. Comparing families
           under a binder also exposes [?p i = q i] or [?p i = x], with
           q or x (possibly a projection) in scope before i. Keep both
           faces. Assignment checks that no later variable escapes. *)
        | Term.VRigid (x, []) as point
          when x = next
               || x < next && points = []
                  &&
                  match rhs with
                  | Term.VCon _ -> true
                  | Term.VRigid (k, ([] | [ Term.EProj _ ])) -> k < x
                  | Term.VDef (op, spine)
                  | Term.VRigid
                      ( _,
                        Term.EApp { Term.operand_raw = Term.VDef (op, spine) }
                        :: _ )
                    when op = st.faces.path_elim ->
                      (* A map applied to a path point, as in the fiber
                         family [λ i → Σ A (λ a → f a ≡ g (q i))].
                         The full candidate still passes scope checking,
                         both endpoint checks and a read-only replay. *)
                      let rec at_point spine =
                        Term.tick st;
                        match spine with
                        | [
                         Term.EApp { Term.operand_raw = Term.VRigid (j, []) };
                         Term.EApp { Term.operand_raw = Term.VRigid (k, _) };
                         _;
                         _;
                         _;
                         _;
                        ] ->
                            j = x && k < x
                        | Term.EApp
                            {
                              Term.operand_raw =
                                Term.VRigid (k, ([] | [ Term.EProj _ ]));
                            }
                          :: rest
                          when k < x ->
                            at_point rest
                        | Term.EProj _ :: rest -> at_point rest
                        | _ -> false
                      in
                      (match rhs with Term.VRigid (k, _) -> k < x | _ -> true)
                      && at_point (Eval.observed_spine st spine)
                  | _ -> false -> (
            let points = Term.EApp { Term.operand_raw = point } :: points in
            let faces = (path, left, right) :: faces in
            match Eval.force st path with
            | Term.VBlocked (id, args, _) when path_application st id ->
                collect
                  (if transposed then level - 1 else x - 1)
                  points faces args
            | Term.VFlex (meta, args) -> (
                match
                  path_spine st
                    (if transposed then level - 2 else x)
                    (x = next && List.compare_length_with points 1 = 0)
                    false args
                with
                | `Invalid -> false
                | (`Pairs | `Variables) as spine ->
                    (* Roll back the whole candidate if any face disagrees
                       or would leave an equation pending. *)
                    trial ~commit:true st (fun () ->
                        let candidate =
                          match faces with
                          | [ _ ] -> projected_line st x rhs
                          | _ -> rhs
                        in
                        if
                          not
                            (assign st level meta
                               (List.rev_append points args)
                               candidate)
                        then raise Term.Mismatch;
                        List.iter check faces;
                        if
                          spine = `Pairs || candidate != rhs || pending
                          || x < next
                             &&
                             match rhs with
                             | Term.VRigid (_, Term.EApp _ :: _) -> true
                             | _ -> false
                        then
                          unify st Read level
                            (List.fold_left (Eval.apply_elim st)
                               (Eval.force st path) points)
                            rhs)
                    = Fits)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  names.zero >= 0 && names.one >= 0
  &&
  match (blocked, rhs) with
  | ( Term.EApp { Term.operand_raw = Term.VRigid (a, []) as arg }
      :: ([
            Term.EApp { Term.operand_raw = Term.VRigid (i, []) as point };
            Term.EApp path;
            _;
            _;
            _;
            _;
          ] as line),
      Term.VDef
        ( op,
          Term.EApp { Term.operand_raw = Term.VRigid (b, []) }
          :: ([
                Term.EApp { Term.operand_raw = Term.VRigid (j, []) };
                _;
                _;
                _;
                _;
                _;
              ] as other) ) )
    when op = st.faces.path_elim && a = b
         && a = level - 1
         && i = j
         && i = level - 2 ->
      (* Strip the common fresh argument from two function-valued lines.
         Solve the path with both faces intact and replay the full equation
         without making any further assignments. *)
      let path = Eval.force_operand st path in
      trial ~commit:true st (fun () ->
          if not (assign_path st level line (Term.VDef (op, other))) then
            raise Term.Mismatch;
          unify st Read level
            (Eval.apply st (Eval.apply st (Eval.force st path) point) arg)
            rhs)
      = Fits
  | ( [
        Term.EApp { Term.operand_raw = Term.VRigid (i, []) as point };
        Term.EApp path;
        Term.EApp right;
        Term.EApp left;
        _;
        _;
      ],
      Term.VDef
        ( op,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (j, []) };
            Term.EApp { Term.operand_raw = Term.VBlocked (_, _, blocker) };
            _;
            _;
            _;
            _;
          ] ) )
    when op = st.faces.path_elim && i = j
         && i = level - 2
         && blocker = Term.rigid -> (
      let path = Eval.force_operand st path in
      let right = Eval.force_operand st right in
      let left = Eval.force_operand st left in
      (* Extensionality can introduce the domain variable after the
         interval variable: [?p Γ x @ i = q x @ i]. Abstract the two
         variables in application order. The intact path eliminator
         computes both endpoints when checking the candidate. *)
      match Eval.observed st (Eval.force st path) with
      | Term.VFlex
          ( meta,
            (Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: rest as
             args) )
        when x = level - 1
             && List.for_all
                  (function
                    | Term.EApp { Term.operand_raw = Term.VRigid (k, []) } ->
                        k < i
                    | _ -> false)
                  rest ->
          trial ~commit:true st (fun () ->
              if
                not
                  (assign st level meta
                     (Term.EApp { Term.operand_raw = point } :: args)
                     rhs)
              then raise Term.Mismatch;
              check (path, left, right);
              unify st Read level (Eval.apply st (Eval.force st path) point) rhs)
          = Fits
      | _ -> false)
  | _ -> collect (if transposed then level - 2 else level - 1) [] [] blocked

(* Comparing two copies of the same Pi body can expose [(?p @ i) x]
   only after evaluating [(q @ i) x] to a stuck helper. Recover [q]
   from the other closure only if the new equations actually compare
   these lines at the fresh argument. The captured type, including both
   faces, must agree. Leave all constraints for the ordinary retry. *)
and recover_function_line st level pending left right =
  let recover flex named =
    match
      ( Eval.observed st (Eval.force st flex),
        Eval.observed st (Eval.force st named) )
    with
    | ( Term.VBlocked
          ( elim,
            (Term.EApp { Term.operand_raw = Term.VRigid (i, []) }
             :: Term.EApp path
             :: boundary as line),
            _ ),
        Term.VDef
          (fn, Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: prefix) )
      when elim = st.Term.faces.path_elim
           && i = j
           && i = level - 1
           && List.compare_length_with boundary 4 = 0
           && fn >= 0 && awaits_argument st fn -> (
        let path = Eval.force_operand st path in
        let observes a b =
          match (Eval.observed st a, Eval.observed st b) with
          | ( Term.VBlocked
                ( id,
                  Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: args,
                  _ ),
              Term.VBlocked
                ( _,
                  Term.EApp { Term.operand_raw = Term.VRigid (y, []) }
                  :: Term.EApp { Term.operand_raw = Term.VRigid (k, []) }
                  :: _,
                  reason ) ) ->
              id = elim && args == line && x = level && y = level && k = i
              && reason = Term.rigid
          | _ -> false
        in
        let rec find = function
          | (eq : Term.postponed) :: rest as all when all != pending ->
              Term.tick st;
              if
                (not eq.Term.guarded)
                && eq.level = level + 1
                && (observes eq.left eq.right || observes eq.right eq.left)
              then Some eq
              else find rest
          | _ -> None
        in
        match (Eval.observed st (Eval.force st path), find st.postponed) with
        | Term.VFlex (meta, args), Some eq
          when List.for_all
                 (fun arg ->
                   Term.tick st;
                   match arg with
                   | Term.EApp { Term.operand_raw = Term.VRigid (k, []) } ->
                       k < i
                   | _ -> false)
                 args ->
            ignore
              (trial ~commit:true st (fun () ->
                   let declared = applied_type st (Term.global st fn) prefix in
                   unify st Read level declared
                     (Term.VDef (st.faces.path, boundary));
                   if not (assign st level meta args (Term.VDef (fn, prefix)))
                   then raise Term.Mismatch;
                   unify st Read eq.Term.level eq.left eq.right))
        | _ -> ())
    | _ -> ()
  in
  match (Eval.observed_fields st left, Eval.observed_fields st right) with
  | ( [ { Term.operand_raw = Term.VBlocked _ as flex } ],
      [ { Term.operand_raw = Term.VDef _ as named } ] )
  | ( [ { Term.operand_raw = Term.VDef _ as named } ],
      [ { Term.operand_raw = Term.VBlocked _ as flex } ] ) ->
      recover flex named
  | _ -> ()

(* A neutral path application against something else. Eta for paths
   applies the other side to a fresh variable as a function, so compare
   [p @ r] there as the application [p r]. [r] is not an endpoint, or the
   path application would have reduced. *)
and path_unfold st spine =
  match List.rev spine with
  | Term.EApp _ :: Term.EApp _ :: Term.EApp _ :: Term.EApp _
    :: Term.EApp path
    :: Term.EApp point
    :: rest ->
      let path = Eval.force_operand st path in
      let point = Eval.force_operand st point in
      List.fold_left (Eval.apply_elim st) (Eval.apply st path point) rest
  | _ -> raise Term.Mismatch

and unify_path st (mode @ local) level left left_spine right right_spine =
  if path_application st left then
    unify st mode level
      (path_unfold st left_spine)
      (Term.VDef (right, right_spine))
  else
    unify st mode level
      (Term.VDef (left, left_spine))
      (path_unfold st right_spine)

and awaits_argument st id =
  match (Term.global st id).Term.definition with
  | Term.Function { Term.tree = Some _; _ } -> true
  | _ -> false

and unify_constructor_function st (mode @ local) level id spine constructor =
  match applied_type st (Term.global st id) spine with
  | Term.VPi (binder, _, codomain)
    when binder.visibility = Term.Explicit
         && (not (binder.irrelevant || binder.erased))
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      (* A constructor missing one field can be the function compared to
         a substitution. Require the same visible result datatype before
         comparing the two applications at a fresh variable. *)
      match constructor with
      | Term.VCon (c, fields) when c >= 0 && not (Term.global st c).sealed -> (
          let info = Term.constructor_info st c in
          if
            info.fields = 0
            || List.compare_length_with fields (info.fields - 1) <> 0
          then raise Term.Mismatch;
          let fresh = Term.VRigid (level, []) in
          match Eval.force st (Eval.instantiate st codomain fresh) with
          | Term.VDef (target, _)
            when target = info.datatype
                 && (not (Term.global st target).sealed)
                 &&
                 let data = Term.datatype_info st target in
                 data.defined && not data.record ->
              unify st mode (level + 1)
                (Eval.apply st (Term.VDef (id, spine)) fresh)
                (Eval.apply st constructor fresh)
          | _ -> raise Term.Mismatch)
      | _ -> raise Term.Mismatch)
  (* A named path such as [cong f p] may reduce at a generic point to
     a path constructor. Preserve its boundary wrapper. *)
  | Term.VDef (path, boundary) when path >= 0 && path = st.Term.faces.path -> (
      let fresh = Term.VRigid (level, []) in
      match
        Eval.observed st
          (Eval.force st (Eval.apply st (Term.VDef (id, spine)) fresh))
      with
      | Term.VDef
          ( head,
            Term.EApp { Term.operand_raw = Term.VRigid (i, []) }
            :: Term.EApp { Term.operand_raw = Term.VCon _ as actual }
            :: faces )
        when path_application st head && i = level
             && List.compare_length_with faces 4 = 0 ->
          unify_spine st mode (level + 1) boundary faces;
          unify st mode (level + 1) actual constructor
      | Term.VBlocked (_, _, blocker) when blocker >= 0 ->
          (* Retry the original path, preserving the constructor boundary
             while an overloaded argument waits for its carrier. *)
          postpone st mode level (Term.VDef (id, spine)) constructor
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* Compare checked functions at a Pi type by applying them to a fresh
   argument. The applications can determine universes left open by the
   telescope equations. Distinct datatype heads remain nominal. *)
and unify_partial_functions st (mode @ local) level left left_spine right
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
    ( applied_type st left_entry left_spine,
      applied_type st right_entry right_spine )
  with
  | Term.VDef (id, l), Term.VDef (other, r)
    when id = st.Term.faces.path && other = id ->
      (* Both checked definitions still await an interval pattern. The
         fresh variable is neutral, so path application runs their clauses. *)
      unify_spine st mode level l r;
      let fresh = Term.VRigid (level, []) in
      unify st mode (level + 1)
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh)
  | ( Term.VPi (left_binder, left_domain, left_codomain),
      Term.VPi (right_binder, right_domain, right_codomain) )
    when left_binder.Term.visibility = right_binder.Term.visibility
         && not (left_binder.irrelevant || right_binder.irrelevant) ->
      unify st mode level left_domain right_domain;
      let fresh = Term.VRigid (level, []) in
      let inner = level + 1 in
      unify st mode inner
        (Eval.instantiate st left_codomain fresh)
        (Eval.instantiate st right_codomain fresh);
      unify st mode inner
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh)
  | _ -> raise Term.Mismatch

(* The erased applications agree regardless of their witnesses. During
   elaboration, a checked witness can solve an underscore whose scope admits
   it. A failed assignment adds no equation. Bare proof tokens have no
   witnesses, so they cannot require the enclosing inspection to replay. *)
and reuse_erased_evidence st (mode @ local) level left right =
  let rec evidence value =
    match Eval.force st value with
    | Term.VDef (id, [ Term.EApp inner ]) when id = Term.erased ->
        let inner = Eval.force_operand st inner in
        Term.tick st;
        evidence inner
    | other -> other
  in
  match (left, right) with
  | [ Term.EApp left ], [ Term.EApp right ] when can_solve mode ->
      let left = Eval.force_operand st left in
      let right = Eval.force_operand st right in
      let left = evidence left and right = evidence right in
      let reuse proof = function
        | Term.VFlex (meta, spine)
          when st.Term.metas.(meta).Term.irrelevant_goal -> (
            match proof with
            | Term.VDef (id, _) when id = Term.erased -> false
            | _ -> (
                (* As upstream's [compareIrrelevant], a failed assignment,
                   such as [_m := _m] once the witnesses agree, falls back
                   without an error. *)
                let depth = st.depth in
                try assign st level meta spine proof
                with Term.Mismatch ->
                  st.depth <- depth;
                  false))
        | _ -> false
      in
      if not (reuse right left) then ignore (reuse left right)
  | _ -> ()

(* Peel successors out of a known addition result when the second addend
   is stuck on a rigid head. Zero would return that neutral unchanged;
   only a successor can produce a constructor here. The final neutral
   must be the second addend or a sum with that same second addend. *)
and invert_successor_sum st level id spine result =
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
          unify st Solve level unknown (Term.VLit (Term.Nat 0));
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
                | value when same st level value right ->
                    Some (count, Term.VLit (Term.Nat 0))
                | Term.VBlocked
                    (head, [ Term.EApp second; Term.EApp first ], blocker)
                  when let second = Eval.force_operand st second in
                       head = id && blocker = Term.rigid
                       && same st level second right ->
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
                  unify st Solve level unknown (successors count tail);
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
  | Term.VBlocked (id, _, blocker) when settled st blocker = Term.rigid ->
      Some (Head_constant id)
  | Term.VDef (id, _) when id <> Term.erased -> Some (Head_constant id)
  | Term.VCon (constructor, _) -> Some (Head_constant constructor)
  | Term.VLit literal -> (
      match literal_head st literal with
      | Head_unknown -> None
      | head -> Some head)
  | Term.VRigid (variable, _) -> Some (Head_rigid variable)
  | Term.VPi _ -> Some Head_pi
  | Term.VSort _ -> Some Head_sort
  | Term.VDef _ | Term.VBlocked _ | Term.VFlex _ | Term.VLam _ | Term.VLevel _
    ->
      None

(* Upstream [useInjectivity] for [f us = v] with [f us] blocked on a
   metavariable and [v] not. Returns whether the equation was handled. *)
and use_injectivity st level id spine blocker other =
  (* Agda makes a function with rewrite rules not injective. *)
  if Term.rewrite_uninvertible st id then false
  else
    match clause_inverse st id with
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
              | Head_pi | Head_sort | Head_rigid _ | Head_unknown -> true
              | Head_argument _ -> false
              | Head_constant id -> (
                  match (Term.global st id).Term.definition with
                  | Term.Axiom | Term.Datatype _ -> true
                  | Term.Constructor { Term.datatype; Term.fields; _ } ->
                      fields = 0
                      || not (Term.datatype_info st datatype).Term.record
                  | Term.Function _ | Term.Primitive _ -> false)
            in
            let instantiate_head clause =
              if clause.arity > count then raise_notrace Exit;
              let head =
                match clause.result with
                | Head_argument position -> (
                    match value_head st (List.nth arguments position) with
                    | None -> raise_notrace Exit
                    | Some head -> head)
                | head -> head
              in
              if count > clause.arity && not (super_rigid head) then
                (Head_unknown, clause)
              else (head, clause)
            in
            (* An eta record result is compared by its fields, and upstream
             skips the comparison entirely when they are all irrelevant.
             Without the type at hand, leave such an equation open. *)
            let eta_result = function
              | Head_constant id, _ -> (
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
              let visible (_, clause) =
                Term.tick st;
                clause.arity = count
                &&
                match clause.result with
                | Head_constant c -> (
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
                       (fun (head, _) -> head = Head_constant ctor)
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
                            (fun clause -> clause.arity > count)
                            clauses -> (
                    (* Opening a function is an eta comparison, not another
                       inversion. Stop as soon as a clause can be inspected. *)
                    let arity =
                      List.fold_left
                        (fun n clause -> min n clause.arity)
                        max_int clauses
                    in
                    let rec expand level supplied type_ left right =
                      Term.tick st;
                      if supplied = arity then (
                        unify st Solve level left right;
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
                    match applied_type st (Term.global st id) spine with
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
                      head = Head_unknown || head = Head_constant id)
                    clauses
                in
                let inverted () =
                  match Eval.force st other with
                  | Term.VBlocked (other_id, other_spine, blocker)
                    when other_id = id && fixed_for_spine st blocker
                         && not reduces_to_self ->
                      unify_stuck_spines st Solve level id spine other_spine;
                      true
                  | _ -> (
                      match value_head st other with
                      | None -> false
                      | Some (Head_constant head)
                        when head = id && reduces_to_self ->
                          false
                      | Some head -> (
                          match
                            List.filter
                              (fun (found, _) ->
                                found = head || found = Head_unknown)
                              clauses
                          with
                          | [] -> raise Term.Mismatch
                          | [ (_, clause) ] ->
                              invert_clause st level id spine blocker arguments
                                clause other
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
and invert_clause st level id spine blocker arguments clause other =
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
    | Any number -> (
        match variables.(number) with
        | Some value -> value
        | None ->
            let value = Term.VFlex (Term.fresh_meta st, scope) in
            variables.(number) <- Some value;
            value)
    | Literal literal -> Term.VLit literal
    | Constructor (constructor, patterns) ->
        Term.VCon
          ( constructor,
            List.rev_map
              (fun pattern -> { Term.operand_raw = build scope pattern })
              patterns )
    | Dot (term, bounds) -> Eval.eval st (List.map (bound scope) bounds) term
  and bound scope = function
    | Pattern pattern -> { Term.operand_raw = build scope pattern }
    | Let (term, bounds) ->
        { Term.operand_raw = Eval.eval st (List.map (bound scope) bounds) term }
    | Unused -> { Term.operand_raw = Term.VLit (Term.Nat 0) }
  in

  let compare ~dots position pattern =
    let argument = List.nth arguments position in
    match pattern with
    | Any number when not dots -> (
        (* A variable stands for its argument unless a pattern has already
           used it. *)
        match variables.(number) with
        | None -> variables.(number) <- Some argument
        | Some value -> unify st Solve level argument value)
    | (Constructor _ | Literal _) when not dots ->
        let scope =
          match Eval.force st argument with
          | Term.VFlex (_, scope) -> scope
          | _ -> context
        in
        unify st Solve level argument (build scope pattern)
    | Dot _ when dots -> unify st Solve level argument (build context pattern)
    | Any _ | Constructor _ | Literal _ | Dot _ -> ()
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
        try unify st Solve level result expected
        with Term.Mismatch -> st.depth <- depth)
    | _ -> ()
  in
  let typed_constructors () =
    ignore
      (along 0 (Term.global st id).Term.type_value
         (fun position argument domain ->
           match List.nth_opt clause.patterns position with
           | Some (Constructor _) -> typed_constructor position argument domain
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
    (* Dot patterns come last, once the variables they use stand for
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
      unify st Solve level reduced other;
      true
  | exception error ->
      rollback ();
      raise error

and unify_eta st (mode @ local) level constructor fields other constructor_left
    =
  let info =
    Term.datatype_info st (Term.constructor_info st constructor).Term.datatype
  in
  let count = List.length fields in
  let rec each index = function
    | [] -> ()
    | field :: rest ->
        (* An irrelevant field is the same whatever it holds. *)
        let field = Eval.force_operand st field in
        (if not (Term.irrelevant_field info index) then
           let projected =
             Eval.project st other index info.Term.projections.(index)
           in
           if constructor_left then unify st mode level field projected
           else unify st mode level projected field);
        each (index - 1) rest
  in
  each (count - 1) fields [@nontail]

(* Upstream's [compareInterval]. Two interval expressions are equal when
   each is below the other in the free De Morgan algebra over their atoms,
   which holds when every conjunction of one disjunctive normal form is below
   a conjunction of the other. An expression that waits for a metavariable is
   compared as it stands, and otherwise waits. Unequal forms of bare
   variables differ for good; with other atoms they wait, as upstream. *)
and unify_interval st (mode @ local) level left right =
  (* The only nullary interval expressions are endpoints. Two copies of
     the same endpoint have identical normal forms and no blockers. *)
  if
    match (left, right) with
    | Term.VDef (i, []), Term.VDef (j, []) -> i = j
    | _ -> false
  then ()
  else if interval_blocked st left || interval_blocked st right then (
    if not (same_interval_term st level left right) then
      postpone st mode level left right)
  else
    let left_form = interval_form st left
    and right_form = interval_form st right in
    if
      not
        (interval_below st level left_form right_form
        && interval_below st level right_form left_form)
    then
      if interval_canonical left_form && interval_canonical right_form then
        raise Term.Mismatch
      else postpone st mode level left right

and same_interval_term st level left right =
  Term.tick st;
  Term.equal_terms (Eval.quote st level left) (Eval.quote st level right)

and interval_blocked st value =
  match Eval.force st value with
  | Term.VFlex _ -> true
  | Term.VBlocked (_, _, blocker) -> blocker <> Term.rigid
  | _ -> false

and interval_expression st value =
  match Eval.interval_view st value with
  | Eval.Interval_atom -> false
  | _ -> true

and interval_canonical form =
  List.for_all
    (List.for_all (fun (atom, _) ->
         match atom with Term.VRigid (_, []) -> true | _ -> false))
    form

(* [left ≤ right]: every conjunction on the left is below some conjunction on
   the right, that is, contains all of its literals. *)
and interval_below st level left right =
  if
    Rigid_clauses.large left && Rigid_clauses.large right
    && st.Term.operand_capture = None
    && not (Eval.rewriting_active st)
  then
    match Rigid_clauses.below st level left right with
    | Some result -> result
    | None -> general_below st level left right
  else general_below st level left right

and general_below st level left right =
  List.for_all
    (fun left_clause ->
      List.exists
        (fun right_clause ->
          List.for_all
            (fun (atom, positive) ->
              List.exists
                (fun (other, other_positive) ->
                  Term.tick st;
                  positive = other_positive && same st level atom other)
                left_clause)
            right_clause)
        right)
    left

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
      unify st mode level
        (Eval.force_operand st left)
        (Eval.force_operand st right)
  | _ -> raise Term.Mismatch

(* [compareElims] starts a new problem for each compared argument.
   Siblings share the parent depth. Nested inversion has its own limit. *)
and unify_argument st (mode @ local) level left right =
  let depth = st.Term.argument_depth in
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
      unify_argument st mode level left right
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
  if left != right && not (probe_spines st mode left right) then
    let nonvariant = nonvariant_arguments st id in
    if nonvariant = 0 then unify_spine st mode level left right
    else
      let rec go left right =
        match (left, right) with
        | [], [] -> 0
        | Term.EApp left :: left_rest, Term.EApp right :: right_rest ->
            let left = Eval.force_operand st left in
            let right = Eval.force_operand st right in
            let position = go left_rest right_rest in
            (if
               position >= max_polarity_arguments
               || nonvariant land (1 lsl position) = 0
             then unify_argument st mode level left right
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
      ignore (go left right)

and unify_sort st (mode @ local) level left right =
  match (left, right) with
  | Term.VUniverse left, Term.VUniverse right
  | Term.VProposition left, Term.VProposition right ->
      unify st mode level left right
  | Term.VOmega left, Term.VOmega right
  | Term.VStrict_omega left, Term.VStrict_omega right
  | Term.VProposition_omega left, Term.VProposition_omega right ->
      if left <> right && not st.Term.omega_in_omega then raise Term.Mismatch
  | Term.VStrict left, Term.VStrict right -> unify st mode level left right
  | Term.VInterval_universe, Term.VInterval_universe
  | Term.VLevel_universe, Term.VLevel_universe
  | Term.VSize_universe, Term.VSize_universe ->
      ()
  | _ -> raise Term.Mismatch

(* Atoms are deduplicated only syntactically, so two atoms of one side can be
   convertible ([f x] and [f tt] by record eta). Equal counts with a one-sided
   inclusion would then let [f x ⊔ f tt] equal [f tt ⊔ c]; each side's atoms
   must be found among the other's. *)
and level_equal st level (left_constant, left_atoms)
    (right_constant, right_atoms) =
  (* A rigid level function stays neutral when its arguments are solved.
     The maximum can therefore retain several copies of one application.
     Only count them as one when every operand has settled to the same
     variable or closed level and the offsets agree. *)
  let settled atom other =
    Term.tick st;
    let operand a b =
      Term.tick st;
      match (a, b) with
      | Term.EApp a, Term.EApp b -> (
          let a = Eval.force_operand st a in
          let b = Eval.force_operand st b in
          match (Eval.force st a, Eval.force st b) with
          | Term.VRigid (x, []), Term.VRigid (y, [])
          | Term.VLevel (x, []), Term.VLevel (y, []) ->
              x = y
          | _ -> false)
      | _ -> false
    in
    match (atom, other) with
    | Term.VRigid (id, args), Term.VRigid (other, spine) ->
        id = other && List.equal operand args spine
    | _ -> false
  in
  let included equal atoms others =
    List.for_all
      (fun (atom, offset) ->
        List.exists
          (fun (other, other_offset) ->
            offset = other_offset && equal atom other)
          others)
      atoms
  in
  left_constant = right_constant
  &&
  if List.compare_lengths left_atoms right_atoms = 0 then
    included (same st level) left_atoms right_atoms
    && included (same st level) right_atoms left_atoms
  else
    (* Bound the number of candidates on the shorter side. *)
    st.Term.operand_capture = None
    && (not (Eval.rewriting_active st))
    && (List.compare_length_with left_atoms 8 <= 0
       || List.compare_length_with right_atoms 8 <= 0)
    && included settled left_atoms right_atoms
    && included settled right_atoms left_atoms

and unify_level st (mode @ local) level left right =
  let left_view = Eval.level_view st left in
  let right_view = Eval.level_view st right in
  if not (level_equal st level left_view right_view) then
    let rec has_meta = function
      | Term.Meta _ -> true
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          false
      | Term.Lam (_, body) | Term.Proj (body, _, _) -> has_meta body
      | Term.Pi (_, left, right) | Term.App (left, right) ->
          has_meta left || has_meta right
      | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
        ->
          has_meta body
    in
    (* A call stuck on a variable can still change once a metavariable among
       its arguments is solved, so the equation waits for that. *)
    let flexible (atom, _) =
      match Eval.force st atom with
      | Term.VFlex _ -> true
      | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid -> true
      | Term.VBlocked _ as stuck -> has_meta (Eval.quote st level stuck)
      | _ -> false
    in
    (* The head of [β ?i ?j] stays rigid, but other constraints can
       settle its operands. Retain the whole shifted maximum for retry.
       Such an application cannot itself be assigned zero by [all_zero]. *)
    let has_flexible (_, atoms) =
      List.exists
        (function
          | (Term.VRigid (_, _ :: _) as atom), _
            when st.Term.operand_capture = None
                 && not (Eval.rewriting_active st) ->
              Term.tick st;
              Eval.readback_has_meta st level
                (fun id -> not (Term.meta_frozen st id))
                atom
          | atom -> flexible atom)
        atoms
    in
    (* [meta + offset = other] has the solution [other - offset] when every
       component of the other level is at least [offset]. *)
    let subtract (constant, atoms) offset =
      if
        List.for_all (fun (_, existing) -> existing >= offset) atoms
        && (constant >= offset || (constant = 0 && atoms <> []))
      then
        Some
          (Eval.level_make
             (max 0 (constant - offset))
             (List.map
                (fun (atom, existing) -> (atom, existing - offset))
                atoms))
      else None
    in
    (* [?a = ?a ⊔ b] only bounds [b] by [?a]; it waits instead of failing
       the occurs check. [?a = suc ?a ⊔ b] still fails it. *)
    let among meta offset (_, atoms) =
      List.exists
        (fun (atom, other_offset) ->
          Term.tick st;
          other_offset <= offset
          &&
          match Eval.force st atom with
          | Term.VFlex (other, _) -> other = meta
          | _ -> false)
        atoms
    in
    let assign (constant, atoms) other =
      match atoms with
      | [ (atom, offset) ] when constant = 0 || constant <= offset -> (
          match Eval.force st atom with
          | Term.VFlex (meta, _) when among meta offset other -> false
          | Term.VFlex (meta, spine) -> (
              match subtract other offset with
              | Some value ->
                  solve st level meta spine value left right;
                  true
              | None -> false)
          | _ -> false)
      | _ -> false
    in
    (* In [max(?m + k, i + a, ...) = target], discard a rigid component
       only when the target contains the same variable at a strictly
       greater offset. Equal offsets could mask a smaller solution.
       Reuse [assign] to subtract k from every target component. *)
    let raised_maximum (constant, atoms) ((_, targets) as target) =
      let raised i a =
        List.exists
          (fun (atom, b) ->
            Term.tick st;
            match atom with Term.VRigid (j, []) -> i = j && a < b | _ -> false)
          targets
      in
      let rec remaining meta = function
        | [] -> (
            match meta with
            | Some entry -> assign (0, [ entry ]) target
            | None -> false)
        | ((Term.VFlex _, _) as entry) :: rest when Option.is_none meta ->
            remaining (Some entry) rest
        | (Term.VRigid (i, []), a) :: rest when raised i a ->
            remaining meta rest
        | _ -> false
      in
      constant = 0
      && List.compare_length_with atoms 2 >= 0
      && List.for_all
           (function Term.VRigid (_, []), _ -> true | _ -> false)
           targets
      && remaining None atoms
    in
    let all_zero (constant, atoms) =
      constant = 0
      && List.for_all (fun (_, offset) -> offset = 0) atoms
      && List.for_all flexible atoms
    in
    (* Each atom of a maximum that is zero is zero. A single atom that is a
       blocked call is the whole side, so comparing it with zero again
       would come back here: it is inverted as other blocked calls are, or
       the equation waits. *)
    let zero_atoms = function
      | [ (atom, _) ] -> (
          match Eval.force st atom with
          | Term.VBlocked (id, spine, blocker) ->
              if not (use_injectivity st level id spine blocker Term.zero_level)
              then postpone st Solve level left right
          | _ -> unify st Solve level atom Term.zero_level)
      | atoms ->
          List.iter
            (fun (atom, _) -> unify st Solve level atom Term.zero_level)
            atoms
    in
    if not (can_solve mode) then raise Term.Mismatch
    else if absorb_level_maximum st level left right then ()
    else if assign left_view right_view then ()
    else if assign right_view left_view then ()
    else if raised_maximum left_view right_view then ()
    else if raised_maximum right_view left_view then ()
    else if right_view = (0, []) && all_zero left_view then
      zero_atoms (snd left_view)
    else if left_view = (0, []) && all_zero right_view then
      zero_atoms (snd right_view)
    else if has_flexible left_view || has_flexible right_view then
      postpone st mode level left right
    else raise Term.Mismatch

(* [a = a ⊔ b] constrains [b] without choosing it. The reciprocal
   equation [b = a ⊔ b] makes [a = b] necessary. For a local variable
   and an applied meta, require that variable in the same variable
   spine on both bounds, even when extra binders surround one of them. *)
and absorb_level_maximum st level left right =
  (* Check syntax only. Pending applications need not yet be reducible. *)
  let same a b =
    match (Eval.observed st a, Eval.observed st b) with
    | Term.VRigid (x, []), Term.VRigid (y, []) -> x = y
    | ( Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]),
        Term.VLevel (0, [ (Term.VRigid (y, []), 1) ]) ) ->
        x = y
    | Term.VFlex (x, xs), Term.VFlex (y, ys) when x = y ->
        List.equal
          (fun x y ->
            Term.tick st;
            match (x, y) with
            | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
                Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
                i = j
            | ( Term.EApp { Term.operand_raw = Term.VFlex (i, []) },
                Term.EApp { Term.operand_raw = Term.VFlex (j, []) } ) ->
                i = j && Term.meta_frozen st i
            | _ -> false)
          xs ys
    | _ -> false
  in
  let supported a b =
    match (Eval.observed st a, Eval.observed st b) with
    | Term.VFlex (x, []), Term.VFlex (y, (_ :: _ as args))
    | Term.VFlex (y, (_ :: _ as args)), Term.VFlex (x, [])
      when x < y && Term.meta_frozen st x && st.Term.metas.(x).Term.kept
           && not st.metas.(y).Term.kept ->
        (* Rescoping prepends generalized parameters to the reversed
           spine. Require distinct frozen parameters followed by ordinary
           binders, and the level itself in the parameter prefix. *)
        let rec variables limit = function
          | [] -> true
          | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
            when i >= 0 && i < limit ->
              Term.tick st;
              variables i rest
          | _ -> false
        in
        let rec parameters limit found = function
          | Term.EApp { Term.operand_raw = Term.VFlex (i, []) } :: rest
            when i < limit && Term.meta_frozen st i && st.metas.(i).Term.kept ->
              Term.tick st;
              parameters i (found || i = x) rest
          | rest -> found && variables level rest
        in
        parameters y false args
    | Term.VFlex (x, xs), Term.VFlex (y, ys) ->
        (* Two applied metas can share a level when their arguments
           name the same distinct slots in binder order. *)
        let rec aligned limit xs ys =
          match (xs, ys) with
          | [], [] -> true
          | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: xs,
              Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: ys ) ->
              Term.tick st;
              i = j && i >= 0 && i < limit && aligned i xs ys
          | _ -> false
        in
        x <> y && aligned level xs ys
    | Term.VRigid (x, []), Term.VFlex (_, args)
    | Term.VFlex (_, args), Term.VRigid (x, [])
    | Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]), Term.VFlex (_, args)
    | Term.VFlex (_, args), Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]) ->
        (* Generalization can append earlier slots after written binders.
           Keep the ordered walk cheap and check the whole permutation
           for duplicates only when it encounters an inversion. *)
        let rec absent y = function
          | [] -> true
          | Term.EApp { Term.operand_raw = Term.VRigid (z, []) } :: tail ->
              Term.tick st;
              y <> z && absent y tail
          | _ -> false
        in
        let rec permuted found = function
          | [] -> found
          | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: rest
            when y >= 0 && y < level ->
              Term.tick st;
              absent y rest && permuted (found || x = y) rest
          | _ -> false
        in
        let rec binds limit found = function
          | [] -> found
          | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: rest
            when y >= 0 && y < limit ->
              Term.tick st;
              binds y (found || x = y) rest
          | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: _
            when y > limit && y < level ->
              permuted false args
          | _ -> false
        in
        binds level false args
    | _ -> false
  in
  (* Preserve the successor as part of the bound. Both equations must
     contain the same maximum, including the offset on the same slot. *)
  let bounds = function
    | Term.VLevel (0, [ (a, 0); (b, 0) ]) -> Some (a, b)
    | Term.VLevel
        (0, [ ((Term.VFlex _ as m), 0); ((Term.VRigid (_, []), 1) as atom) ])
    | Term.VLevel
        (0, [ ((Term.VRigid (_, []), 1) as atom); ((Term.VFlex _ as m), 0) ]) ->
        Some (m, Term.VLevel (0, [ atom ]))
    | _ -> None
  in
  (* Two different atoms equal to the same three-way maximum must
     coincide. Keep the third atom in the delayed equation. *)
  let triple single a b c =
    let rec find remaining = function
      | _ when remaining = 0 -> false
      | [] -> false
      | (eq : Term.postponed) :: rest ->
          Term.tick st;
          let candidate other = function
            | Term.VLevel (0, [ (x, 0); (y, 0); (z, 0) ])
              when same x a && same y b && same z c
                   && (same other a || same other b || same other c)
                   && (not (same single other))
                   && supported single other ->
                unify st Solve level single other;
                true
            | _ -> false
          in
          (not eq.Term.guarded)
          && (candidate eq.left eq.right || candidate eq.right eq.left)
          || find (remaining - 1) rest
    in
    find 32 st.postponed
  in
  let meet single maximum =
    match maximum with
    | Term.VLevel
        ( 0,
          [
            ((Term.VFlex _ as a), 0);
            ((Term.VFlex _ as b), 0);
            ((Term.VFlex _ as c), 0);
          ] )
      when same single a || same single b || same single c ->
        if not (triple single a b c) then postpone st Solve level left right;
        true
    | _ -> (
        match bounds maximum with
        | Some (a, b) when supported a b && (same single a || same single b) ->
            let bound = if same single a then b else a in
            let opposite other maximum =
              match bounds maximum with
              | Some (x, y) ->
                  same other bound
                  && ((same x a && same y b) || (same x b && same y a))
              | None -> false
            in
            let rec pending remaining = function
              | _ when remaining = 0 -> false
              | [] -> false
              | equation :: rest ->
                  Term.tick st;
                  (not equation.Term.guarded)
                  && (opposite equation.left equation.right
                     || opposite equation.right equation.left)
                  || pending (remaining - 1) rest
            in
            if pending 32 st.postponed then unify st Solve level single bound
            else postpone st Solve level left right;
            true
        | _ -> false)
  in
  match (left, right) with
  | ( ( Term.VFlex _
      | Term.VRigid (_, [])
      | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) ),
      _ ) ->
      meet left right
  | ( _,
      ( Term.VFlex _
      | Term.VRigid (_, [])
      | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) ) ) ->
      meet right left
  | _ -> false

and solve st level meta spine value left right =
  if
    (not (assign st level meta spine value))
    && not
         (restrict_datatype_arguments st level meta spine value
         && assign st level meta spine value)
  then (
    prune st level meta spine value;
    postpone st Solve level left right)

(* A type [D (E (?A Γ x))] with rigid datatypes [D] and [E] cannot agree
   with [?T Γ] until its flexible argument no longer needs [x]. Follow
   rigid datatypes, postulates, variables, function types, sorts, level
   maxima, non-record constructors and open lambdas inside them. A clause
   application blocked on a rigid variable stays neutral. The same holds
   for addition and multiplication stuck on a variable: the literal fast
   path needs two numerals. A pending match or rewrite can still discard
   arguments. Upstream prunes
   the same metavariables in its occurs check, so [?B Γ = Set (?l Γ A)]
   makes [?l] independent of [A],
   and [?T Γ = ?A Γ x → C] makes [?A] independent of [x]. *)
and restrict_datatype_arguments ?projection st level meta spine value =
  (* Only applications outside the projection are rigid arguments.
     A projection can discard an argument of the record producer. *)
  (* A projected family on a rigid variable also has a rigid head
     without record eta. Only follow its own relevant arguments, after
     the record parameters and receiver, all the way to the universe.
     No reconstruction or comparison of the record is required. *)
  let applied_family data parameters id count =
    let rec telescope skip remaining term =
      Term.tick st;
      match term with
      | Term.Pi (_, _, body) when skip > 0 ->
          telescope (skip - 1) remaining body
      | Term.Pi (binder, _, body)
        when remaining > 0 && not (binder.Term.irrelevant || binder.erased) ->
          telescope 0 (remaining - 1) body
      | Term.Sort (Term.Universe _) -> skip = 0 && remaining = 0
      | _ -> false
    in
    count > 0
    && (not (Eval.rewriting_active st))
    && (not (Term.global st data).Term.sealed)
    && (not (Term.global st id).Term.sealed)
    && telescope (parameters + 1) count (Term.global st id).Term.type_
  in
  let rec rigid_arguments count = function
    | [] -> true
    | Term.EApp _ :: rest -> rigid_arguments (count + 1) rest
    | [ Term.EProj (field, id) ] -> (
        match projection with
        | None -> false
        | Some lookup -> (
            match lookup id with
            | Some (data, index) when field = index -> (
                match (Term.global st data).Term.definition with
                | Term.Datatype
                    ({ Term.record = true; Term.defined = true; _ } as info) ->
                    field >= 0
                    && field < Array.length info.Term.projections
                    && info.projections.(field) = id
                    && (not (Term.irrelevant_field info field))
                    && (info.eta || applied_family data info.parameters id count)
                | _ -> false)
            | _ -> false))
    | Term.EProj _ :: _ -> false
  in
  let rigid_head id =
    match (Term.global st id).Term.definition with
    | Term.Datatype _ -> true
    (* A rewrite rule can erase an argument once its pattern matches. *)
    | Term.Axiom -> Term.rewrite_rules_for st id = []
    | _ -> false
  in
  let rigid_constructor id =
    let info =
      Term.datatype_info st (Term.constructor_info st id).Term.datatype
    in
    (not info.Term.record) && Term.rewrite_rules_for st id = []
  in
  let neutral id arguments blocker =
    blocker = Term.rigid
    && (clause_neutral st id
       ||
       match ((Term.global st id).Term.definition, arguments) with
       | ( Term.Function
             { Term.builtin = Some (Term.Nat_plus | Term.Nat_times); _ },
           [ Term.EApp _; Term.EApp left ] ) -> (
           let left = Eval.force_operand st left in
           match Eval.force st left with
           | Term.VRigid (_, []) -> true
           | _ -> false)
       | _ -> false)
    && Term.rewrite_rules_for st id = []
    && List.for_all
         (function Term.EApp _ -> true | Term.EProj _ -> false)
         arguments
    && nonvariant_arguments st id = 0
  in
  let rigid_type =
    match value with
    | Term.VDef (id, arguments) ->
        rigid_head id
        && List.for_all
             (function Term.EApp _ -> true | Term.EProj _ -> false)
             arguments
    | Term.VCon (id, _ :: _) -> rigid_constructor id
    | Term.VBlocked (id, arguments, blocker) -> neutral id arguments blocker
    | Term.VRigid (_, Term.EApp _ :: _) -> true
    (* The sort of [λ i → A i → Set _] compares [?p Γ] directly
       with [a ⊔ lsuc (?l Γ i)]. The level [a] is already in Γ.
       Drop just the last binder from [?l], leaving the endpoints
       to determine its value. Avoid pruning arbitrary level bounds. *)
    | Term.VLevel (0, [ (x, a); (y, b) ]) -> (
        match (Eval.force st x, a, Eval.force st y, b) with
        | Term.VRigid (local, []), 0, Term.VFlex (other, args), 1
        | Term.VFlex (other, args), 1, Term.VRigid (local, []), 0 ->
            other <> meta
            && Rename.full_context level (Eval.observed_spine st args)
            && Rename.full_context (level - 1) (Eval.observed_spine st spine)
            && local < level - 1
        | Term.VRigid (local, []), 1, Term.VFlex (other, args), 1
        | Term.VFlex (other, args), 1, Term.VRigid (local, []), 1 ->
            (* [?p Γ = lsuc (a ⊔ ?b Γ i)] also fixes a single universe.
               Generalization can move [i] past earlier arguments. Removing
               exactly that slot must recover the complete outer context. *)
            let rec extended size = function
              | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest ->
                  Term.tick st;
                  if i = level - 1 then Rename.full_context size rest
                  else size > 0 && i = size - 1 && extended (size - 1) rest
              | _ -> false
            in
            other <> meta
            && local < level - 1
            && Rename.full_context (level - 1) (Eval.observed_spine st spine)
            && extended (level - 1) (Eval.observed_spine st args)
        | _ -> false)
    | Term.VSort (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _)
    | Term.VPi _ ->
        true
    | _ -> false
  in
  if
    (not rigid_type) || st.Term.metas.(meta).Term.frozen
    || Rename.full_context level (Eval.observed_spine st spine)
  then false
  else
    match argument_heads st [] 0 true spine with
    | Variables (_, allowed, true) ->
        let solved = st.solved in
        let rec restrict scope (allowed @ local) argument =
          Term.tick st;
          Term.enter st;
          (match Eval.force st argument with
          | Term.VFlex (other, spine)
            when other <> meta && not st.metas.(other).Term.frozen -> (
              match argument_heads st [] 0 true spine with
              | Variables (arity, heads, true) ->
                  narrow st other arity heads (stack_ fun head ->
                      contains st head allowed)
              | _ -> ())
          | Term.VDef (id, arguments) ->
              if rigid_head id then restrict_arguments scope allowed arguments
          | Term.VCon (id, fields) when rigid_constructor id ->
              restrict_fields scope allowed fields
          | Term.VBlocked (id, arguments, blocker) ->
              if neutral id arguments blocker then
                restrict_arguments scope allowed arguments
          | Term.VRigid (head, (Term.EApp _ :: _ as arguments)) ->
              (* [?g f x = f x (?z f x y)] forces [?z] to ignore [y]. *)
              if contains st head allowed && rigid_arguments 0 arguments then
                restrict_arguments scope allowed arguments
          | Term.VSort
              ( Term.VUniverse inner
              | Term.VProposition inner
              | Term.VStrict inner ) ->
              restrict scope allowed inner
          | Term.VLevel (_, atoms) -> restrict_atoms scope allowed atoms
          | Term.VLam (_, body) ->
              restrict (scope + 1)
                (stack_ (scope :: allowed))
                (Eval.instantiate st body (Term.VRigid (scope, [])))
          | Term.VPi (_, domain, body) ->
              restrict scope allowed domain;
              restrict (scope + 1)
                (stack_ (scope :: allowed))
                (Eval.instantiate st body (Term.VRigid (scope, [])))
          | _ -> ());
          st.depth <- st.depth - 1
        and restrict_fields scope (allowed @ local) = function
          | [] -> ()
          | field :: rest ->
              restrict scope allowed (Eval.force_operand st field);
              restrict_fields scope allowed rest
        and restrict_arguments scope (allowed @ local) = function
          | [] -> ()
          | Term.EApp argument :: rest ->
              let argument = Eval.force_operand st argument in
              restrict scope allowed argument;
              restrict_arguments scope allowed rest
          | Term.EProj _ :: _ -> ()
        and restrict_atoms scope (allowed @ local) = function
          | [] -> ()
          | (atom, _) :: rest ->
              restrict scope allowed atom;
              restrict_atoms scope allowed rest
        in
        restrict level allowed value;
        st.solved <> solved
    | _ -> false

(* If every argument is headed by a rigid variable, a solution cannot
   inspect one with a pattern match. Drop arguments whose head is absent
   from the right-hand side. With [?g f y y = f y] and
   [?g f y (to x) = f (to x)], the latter drops the second argument; the
   former then becomes a pattern and solves the restricted metavariable. *)
and prune st level meta spine value =
  if not st.Term.metas.(meta).Term.frozen then
    match argument_heads st [] 0 true spine with
    | Variables (arity, arguments, false) ->
        let mentioned =
          Rename.free_variables level (Eval.quote st level value)
        in
        narrow st meta arity arguments (stack_ fun head ->
            contains st head mentioned)
        [@nontail]
    | Rigidly_blocked_argument | Unsupported_argument -> (
        (* The outermost projection makes the neutral argument collector
           stop before its first argument. No variable in the right-hand
           side can change that result. Leave the equation for retry. *)
        match spine with
        | Term.EProj _ :: _
          when st.operand_capture = None && not (Eval.rewriting_active st) ->
            ()
        | _ -> prune_neutral_arguments st level meta spine value)
    | Variables _ -> ()

(* A neutral argument cannot be inspected by pattern matching: a call to
   clauses stuck for good, a postulate or datatype application, a function
   type, or a sort. It may be dropped if a variable absent from the
   right-hand side occurs definitely rigidly in it. Abort pruning on a
   matchable argument, as upstream [prune] and [hasBadRigid] do. Only an
   application of clauses counts as finally stuck: upstream binds the
   natural number builtins such as [_+_] as primitives, and a stuck
   primitive is treated as matchable. *)
and clause_neutral st head =
  match (Term.global st head).Term.definition with
  | Term.Function { Term.builtin = None; _ } -> true
  | _ -> false

(* Postulates and datatypes are neutral at every arity. *)
and type_former st head =
  match (Term.global st head).Term.definition with
  | Term.Axiom | Term.Datatype _ -> true
  | _ -> false

and rigid_outside st level mentioned value =
  (* Whether a variable outside the result occurs definitely rigidly.
     Bound variables of lambdas and function types never count. Arguments
     of a call blocked on a metavariable or on missing clauses may still
     disappear. An irrelevant argument is equal to every other value of
     its type, so its variables are not definitely rigid either. Upstream
     calls this [rigidVarsNotContainedIn]. *)
  let rec forbidden scope value =
    Term.tick st;
    Term.enter st;
    let found =
      match Eval.force st value with
      | Term.VCall _ | Term.VField_transport _ -> assert false
      | Term.VRigid (head, spine) ->
          (head < level && not (contains st head mentioned))
          || forbidden_spine scope spine
      | Term.VDef (head, _) when head = Term.erased -> false
      | Term.VDef (_, spine) -> forbidden_spine scope spine
      | Term.VBlocked (head, spine, blocker) ->
          (blocker = Term.rigid || sealed_blocker st head blocker)
          && forbidden_spine scope spine
      | Term.VCon (_, fields) ->
          List.exists
            (fun field ->
              let field = Eval.force_operand st field in
              forbidden scope field)
            fields
      | Term.VLam (_, body) -> under scope body
      | Term.VPi (_, domain, body) -> forbidden scope domain || under scope body
      | Term.VSort
          ( Term.VUniverse sort_level
          | Term.VProposition sort_level
          | Term.VStrict sort_level ) ->
          forbidden scope sort_level
      | Term.VLevel (_, atoms) ->
          List.exists (fun (atom, _) -> forbidden scope atom) atoms
      | Term.VSort
          ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
          | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
            )
      | Term.VLit _ | Term.VFlex _ ->
          false
    in
    st.Term.depth <- st.depth - 1;
    found
  and under scope body =
    forbidden (scope + 1) (Eval.instantiate st body (Term.VRigid (scope, [])))
  and forbidden_spine scope = function
    | [] -> false
    | Term.EApp argument :: rest ->
        let argument = Eval.force_operand st argument in
        forbidden scope argument || forbidden_spine scope rest
    | Term.EProj _ :: rest -> forbidden_spine scope rest
  in
  (* A neutral head contributes only its arguments. *)
  match value with
  | Term.VDef (head, spine) when head <> Term.erased ->
      forbidden_spine level spine
  | Term.VBlocked (head, spine, blocker)
    when blocker = Term.rigid || sealed_blocker st head blocker ->
      forbidden_spine level spine
  | _ -> forbidden level value

(* A clause can be stuck on a sealed call in its scrutinee. Follow
   the blocker recorded by evaluation, including under another such
   call. An ordinary forward declaration can still acquire clauses. *)
and sealed_blocker st head blocker =
  Term.is_undefined blocker && head >= 0
  && st.Term.operand_capture = None
  && (not (Eval.rewriting_active st))
  && clause_neutral st head
  &&
  let g = Term.global st (Term.undefined_function blocker) in
  g.Term.sealed
  &&
  match g.definition with
  | Term.Function { tree = None; builtin = None; _ } -> true
  | _ -> false

and prune_neutral_arguments st level meta spine value =
  let mentioned = Rename.free_variables level (Eval.quote st level value) in
  let rec collect (arguments @ local) arity spine @ local =
    match spine with
    | [] -> exclave_ Some (arity, arguments)
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        let argument =
          match Eval.force st argument with
          | Term.VDef (id, spine) as applied when path_application st id ->
              (* An interval application and subsequent projections
                 preserve the head of a path variable. For a blocked
                 call keep the actual interval argument. Never prune
                 through a matchable path constructor. *)
              let rec neutral = function
                | Term.EProj _ :: rest ->
                    Term.tick st;
                    neutral rest
                | [ Term.EApp point; Term.EApp path; _; _; _; _ ] as base -> (
                    let point = Eval.force_operand st point in
                    let path = Eval.force_operand st path in
                    match Eval.force st path with
                    | Term.VRigid _ as path -> path
                    | Term.VBlocked _ as path when base == spine ->
                        Eval.apply st path point
                    | _ -> applied)
                | _ -> applied
              in
              neutral spine
          | value -> value
        in
        let keep =
          match argument with
          | Term.VBlocked (id, eliminations, blocker)
            when blocker < Term.rigid && path_application st id ->
              let rec result = function
                | Term.EProj _ :: rest ->
                    Term.tick st;
                    result rest
                | [ Term.EApp point; Term.EApp path; _; _; _; _ ] -> (
                    let point = Eval.force_operand st point in
                    let path = Eval.force_operand st path in
                    (* A recursive or abstract path is neutral while its
                       clauses are unavailable. Reversing the interval
                       preserves the same rigid variable. The definition
                       may discard its ordinary arguments. *)
                    match Eval.force st path with
                    | Term.VBlocked (fn, _, wait)
                      when wait = blocker
                           && Term.undefined_function wait = fn
                           && clause_neutral st fn -> (
                        let point = Eval.force st point in
                        let coordinate =
                          match Eval.interval_view st point with
                          | Eval.Interval_complement inner ->
                              Eval.force st inner
                          | _ -> point
                        in
                        match coordinate with
                        | Term.VRigid (i, []) -> This (contains st i mentioned)
                        | _ -> Null)
                    | _ -> Null)
                | _ -> Null
              in
              result eliminations
          | Term.VRigid (head, _) -> This (contains st head mentioned)
          | Term.VBlocked (head, _, blocker)
            when (blocker = Term.rigid && clause_neutral st head)
                 || sealed_blocker st head blocker ->
              This (not (rigid_outside st level mentioned argument))
          | Term.VDef (head, _) when head <> Term.erased && type_former st head
            ->
              This (not (rigid_outside st level mentioned argument))
          | Term.VPi _ | Term.VSort _ ->
              This (not (rigid_outside st level mentioned argument))
          | _ -> Null
        in
        match keep with
        | This keep -> exclave_ collect (keep :: arguments) (arity + 1) rest
        | Null -> None)
    | Term.EProj _ :: _ -> None
  in
  match collect [] 0 spine with
  | None -> ()
  | Some (arity, arguments) ->
      narrow st meta arity arguments (fun keep -> keep) [@nontail]

and narrow :
    'a.
    Term.t ->
    int ->
    int ->
    'a list @ local ->
    ('a @ local -> bool) @ local ->
    unit =
 fun st meta arity arguments keep ->
  let rec drops (arguments @ local) =
    match arguments with
    | [] -> false
    | argument :: rest -> (not (keep argument)) || drops rest
  in
  if (not (contains st meta st.Term.preserved_meta_scopes)) && drops arguments
  then (
    let origin = st.origin in
    st.origin <- st.metas.(meta).Term.origin;
    let original = st.metas.(meta) in
    let restricted = Term.fresh_meta_born st original.Term.birth in
    (if original.default_level_arity >= 0 then
       let rec retained count (arguments @ local) =
         match arguments with
         | [] -> count
         | argument :: rest ->
             retained (if keep argument then count + 1 else count) rest
       in
       Term.mark_default_level st restricted (retained 0 arguments));
    (* The new head still represents the same evidence obligation.
       Assignment must use only the arguments retained below. *)
    if st.metas.(meta).Term.irrelevant_goal then
      Term.mark_irrelevant_goal st restricted;
    st.origin <- origin;
    let rec apply body index (arguments @ local) =
      match arguments with
      | [] -> body
      | argument :: rest ->
          let body =
            if keep argument then Term.App (body, Term.Var index) else body
          in
          apply body (index - 1) rest
    in
    let body = apply (Term.Meta restricted) (arity - 1) arguments in
    ignore (install st meta arity body))

(* Solve [meta spine := value] when the spine is a pattern and the value stays
   within the metavariable's scope. *)
and assign st level meta spine value =
  if st.Term.metas.(meta).Term.frozen then false
  else
    let depth = st.depth in
    try
      if Rename.full_context level (Eval.observed_spine st spine) then
        let body =
          match Eval.quote_full_solution st meta level value with
          | This body -> body
          | Null -> Rename.rename_full st meta level value
        in
        install st meta level body
      else
        match Rename.rename_pattern st meta level spine value with
        | None -> project_kept_argument st meta spine value
        | Some { Rename.arity; Rename.body } -> install st meta arity body
    with Exit ->
      st.depth <- depth;
      false

(* A generalizable variable is an explicit parameter of the eventual
   signature. Return its unique occurrence in an otherwise non-pattern
   spine. Once frozen, the result may select fields of that parameter.
   Rebuild the reversed projections from the slot outward. An application
   would need a separate scope check for its argument. *)
and project_kept_argument st meta spine = function
  | Term.VFlex (parameter, projections)
    when parameter < meta && st.Term.metas.(parameter).Term.kept
         && (projections = [] || st.metas.(parameter).Term.frozen)
         && not st.metas.(meta).Term.kept ->
      let rec select slot = function
        | [] -> Term.Var slot
        | Term.EApp _ :: _ -> raise Exit
        | Term.EProj (field, projection) :: rest ->
            Term.tick st;
            Term.enter st;
            let record = select slot rest in
            st.depth <- st.depth - 1;
            Term.Proj (record, field, projection)
      in
      let rec find arity position = function
        | [] -> (
            match position with
            | Null -> false
            | This slot -> install st meta arity (select slot projections))
        | Term.EApp { Term.operand_raw = Term.VFlex (argument, []) } :: rest
          when argument = parameter -> (
            Term.tick st;
            match position with
            | Null -> find (arity + 1) (This arity) rest
            | This _ -> false)
        | Term.EApp _ :: rest ->
            Term.tick st;
            find (arity + 1) position rest
        | Term.EProj _ :: _ -> false
      in
      find 0 Null (Eval.observed_spine st spine)
  | _ -> false

and install st meta domain body =
  let rec wrap count term =
    if count = 0 then term
    else wrap (count - 1) (Term.Lam (solution_binder, term))
  in
  set_solution st meta (Eval.eval st [] (wrap domain body));
  true

let convertible st level left right = same st level left right

let equate st level left right =
  let depth = st.Term.depth in
  try Eval.with_record_lines st (fun () -> unify st Solve level left right)
  with Term.Mismatch ->
    st.depth <- depth;
    raise Term.Mismatch

let rec applied st count = function
  | [] -> count = 0
  | Term.EApp _ :: rest when count > 0 ->
      Term.tick st;
      applied st (count - 1) rest
  | _ -> false

let record_fields st constructor spine =
  let rec parameters type_ = function
    | [] -> type_
    | Term.EApp value :: rest -> (
        let value = Eval.force_operand st value in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, codomain) ->
            parameters (Eval.instantiate st codomain value) rest
        | _ -> raise (Term.Internal "record parameter telescope"))
    | Term.EProj _ :: _ -> raise (Term.Internal "record parameter projection")
  in
  parameters (Term.global st constructor).Term.type_value (List.rev spine)

(* Eta makes all values of a record equal when every relevant field is
   itself a singleton, as in [Lift ℓ ⊤]. Open dependent fields and function
   results with fresh variables. Stop at recursive record types. *)
let eta_unit_type st level type_ =
  let rec check level (seen @ local) type_ =
    match Eval.force st type_ with
    | Term.VPi (_, _, codomain) ->
        Term.tick st;
        Term.enter st;
        let result =
          check (level + 1) seen
            (Eval.instantiate st codomain (Term.VRigid (level, [])))
        in
        st.Term.depth <- st.depth - 1;
        result
    | Term.VDef (id, spine) -> (
        match (Term.global st id).Term.definition with
        | Term.Datatype
            {
              Term.record = true;
              Term.eta = true;
              Term.defined = true;
              Term.indices = 0;
              Term.constructors = [| constructor |];
              Term.projections;
              Term.irrelevant;
              Term.parameters;
              _;
            }
          when Array.length projections = Array.length irrelevant
               && applied st parameters spine ->
            if
              Array.for_all
                (fun field ->
                  Term.tick st;
                  field)
                irrelevant
            then true
            else if contains st id seen then false
            else
              let type_ = record_fields st constructor spine in
              Term.enter st;
              let seen = stack_ (id :: seen) in
              let result = fields level seen irrelevant 0 type_ in
              st.depth <- st.depth - 1;
              result
        | _ -> false)
    | _ -> false
  and fields level (seen @ local) irrelevant index type_ =
    if index = Array.length irrelevant then true
    else (
      Term.tick st;
      match Eval.force st type_ with
      | Term.VPi (_, domain, codomain) ->
          (irrelevant.(index) || check level seen domain)
          && fields (level + 1) seen irrelevant (index + 1)
               (Eval.instantiate st codomain (Term.VRigid (level, [])))
      | _ -> raise (Term.Internal "record field telescope"))
  in
  check level [] type_

(* The unique inhabitant needs only introductions: record constructors and
   lambdas. Use the same fresh variables as the singleton test for dependent
   field types. The resulting terms do not refer to those variables. *)
let singleton_term st level type_ =
  let rec construct level type_ =
    Term.tick st;
    Term.enter st;
    let term =
      match Eval.force st type_ with
      | Term.VPi (binder, _, codomain) ->
          Term.Lam
            ( binder,
              construct (level + 1)
                (Eval.instantiate st codomain (Term.VRigid (level, []))) )
      | Term.VDef (id, spine) ->
          let info = Term.datatype_info st id in
          let constructor = info.Term.constructors.(0) in
          fields level info.irrelevant 0
            (record_fields st constructor spine)
            (Term.Con constructor)
      | _ -> raise (Term.Internal "singleton type")
    in
    st.Term.depth <- st.depth - 1;
    term
  and fields level irrelevant index type_ term =
    if index = Array.length irrelevant then term
    else (
      Term.tick st;
      match Eval.force st type_ with
      | Term.VPi (_, domain, codomain) ->
          let field =
            if irrelevant.(index) then Term.Def Term.erased
            else construct level domain
          in
          fields (level + 1) irrelevant (index + 1)
            (Eval.instantiate st codomain (Term.VRigid (level, [])))
            (Term.App (term, field))
      | _ -> raise (Term.Internal "record field telescope"))
  in
  if eta_unit_type st level type_ then Some (construct level type_) else None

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
      Term.arguments = st.argument_depth;
      Term.guarded = true;
    }
    :: st.postponed

let waits_on_guard st (equation : Term.postponed) =
  equation.Term.guarded
  && match Eval.force st equation.left with Term.VFlex _ -> true | _ -> false

(* Run [run] and keep what it does, unless it raises: then its
   assignments, new metavariables, and postponed equations are undone, as
   for a failed [trial]. *)
let undo_on_error st run =
  let outer = st.Term.solution_trail in
  let count = st.meta_count and solved = st.solved in
  let postponed = st.postponed and depth = st.depth and origin = st.origin in
  st.solution_trail <- Some [];
  match run () with
  | result ->
      (match outer with
      | None -> st.solution_trail <- None
      | Some earlier ->
          st.solution_trail <- Some (Option.get st.solution_trail @ earlier));
      result
  | exception error ->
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
      st.solution_trail <- outer;
      raise error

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

(* Whether [type_] is a proposition: a neutral type whose head's type, applied
   to its arguments, ends in [Prop ℓ] or [Propω]. *)
let proposition st ~(variable_type @ local) level type_ =
  let rec result type_ = function
    | [] -> Some type_
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, codomain) ->
            result (Eval.instantiate st codomain argument) rest
        | _ -> None)
    | Term.EProj _ :: _ -> None
  in
  let ends_in_prop head_type spine =
    match result head_type (List.rev spine) with
    | Some type_ -> (
        match Eval.force st type_ with
        | Term.VSort (Term.VProposition _ | Term.VProposition_omega _) -> true
        | _ -> false)
    | None -> false
  in
  match Eval.force st type_ with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) ->
      ends_in_prop (Term.global st id).Term.type_value spine
  | Term.VRigid (variable, spine) when variable >= 0 && variable < level ->
      ends_in_prop (variable_type variable) spine
  | _ -> false

(* A record type with eta whose parameters are all given. *)
let eta_record_type st id spine =
  match (Term.global st id).Term.definition with
  | Term.Datatype
      {
        Term.record = true;
        Term.eta = true;
        Term.defined = true;
        Term.indices = 0;
        Term.constructors = [| _ |];
        Term.projections;
        Term.irrelevant;
        Term.parameters;
        _;
      } ->
      Array.length projections = Array.length irrelevant
      && applied st parameters spine
  | _ -> false

(* Compare already checked arguments at their common type. Constructor
   parameters come from that type, and arguments determine the types of
   later fields. As upstream's [compareElims], two applications of the
   same variable or definition compare their arguments at the head's
   domains, so arguments of a singleton type are equal. As upstream's
   [compareTerm], values of a function type are compared applied to a fresh
   variable, and a constructor of a record type with eta is compared with a
   neutral value field by field. [variable_type] gives the type of a
   variable in scope. Otherwise this path does not
   assign metavariables, except as upstream's [compareIrrelevant]: two
   proofs of a proposition are equal, and a metavariable among them is
   solved when it can be. *)
let rec equate_argument ?(defer_faces = false) st ~(variable_type @ local) level
    type_ left right =
  if not (same st level left right) then (
    Term.tick st;
    Term.enter st;
    let left_value = Eval.force st left and right_value = Eval.force st right in
    (match (Eval.force st type_, left_value, right_value) with
    | Term.VPi (binder, domain, codomain), _, _
      when binder.Term.irrelevant && st.Term.faces.is_one >= 0
           && is_one_type st domain <> None ->
        equate_on_faces ~defer_faces st ~variable_type level
          (Option.get (is_one_type st domain))
          codomain left_value right_value
    | Term.VPi (_, domain, codomain), _, _ ->
        (* As upstream's [compareTerm] at a function type, compare the two
           applied to a fresh variable at the codomain. *)
        let fresh = Term.VRigid (level, []) in
        let variable_type variable =
          if variable = level then domain else variable_type variable
        in
        equate_argument st ~variable_type (level + 1)
          (Eval.instantiate st codomain fresh)
          (Eval.apply st left_value fresh)
          (Eval.apply st right_value fresh)
    | ( Term.VDef
          (id, [ Term.EApp _; Term.EApp _; Term.EApp family; Term.EApp _ ]),
        (Term.VRigid _ | Term.VDef _ | Term.VBlocked _ | Term.VLam _),
        (Term.VRigid _ | Term.VDef _ | Term.VBlocked _ | Term.VLam _) )
      when id = st.faces.path && st.faces.endpoints.zero >= 0 ->
        (* Compare checked paths in the family at a fresh interval
           variable. A path constructor needs its boundary wrapper and
           cannot be applied like a neutral or a lambda. *)
        let family = Eval.force_operand st family in
        let fresh = Term.VRigid (level, []) in
        let variable_type variable =
          if variable = level then
            (Term.global st st.faces.endpoints.zero).Term.type_value
          else variable_type variable
        in
        equate_argument st ~variable_type (level + 1)
          (Eval.apply st family fresh)
          (Eval.apply st left_value fresh)
          (Eval.apply st right_value fresh)
    | ( Term.VDef (data, spine),
        Term.VCon _,
        (Term.VRigid _ | Term.VDef _ | Term.VBlocked _) )
    | ( Term.VDef (data, spine),
        (Term.VRigid _ | Term.VDef _ | Term.VBlocked _),
        Term.VCon _ )
      when eta_record_type st data spine ->
        (* At a record type with eta, upstream compares a constructor with
           a neutral value field by field, at the fields' types. *)
        let info = Term.datatype_info st data in
        let rec fields index type_ =
          if index < Array.length info.Term.projections then (
            Term.tick st;
            match Eval.force st type_ with
            | Term.VPi (_, domain, codomain) ->
                let projection = info.projections.(index) in
                let left = Eval.project st left_value index projection in
                if not (Term.irrelevant_field info index) then
                  equate_argument st ~variable_type level domain left
                    (Eval.project st right_value index projection);
                fields (index + 1) (Eval.instantiate st codomain left)
            | _ -> raise (Term.Internal "record field telescope"))
        in
        fields 0 (record_fields st info.constructors.(0) spine)
    | _ -> equate_neutral st ~variable_type level type_ left_value right_value);
    st.depth <- st.depth - 1)

(* [Some φ] when [type_] is [IsOne φ], the domain of [Partial φ A]. *)
and is_one_type st type_ =
  match Eval.force st type_ with
  | Term.VDef (id, [ Term.EApp face ]) when id = st.Term.faces.is_one ->
      let face = Eval.force_operand st face in
      Some face
  | _ -> None

(* Upstream's [compareTermOnFace]: two elements of [Partial φ A] are equal
   when they agree wherever [φ] holds. For each assignment of endpoints to
   variables that makes a conjunction of [φ] true, both sides are applied to
   the canonical proof there and compared at the codomain. A face that waits
   for a metavariable is not compared here, so the comparison fails. *)
and equate_on_faces ~defer_faces st ~(variable_type @ local) level face codomain
    left right =
  match face_maps st face with
  | None -> raise Term.Mismatch
  | Some maps ->
      let proof = Term.VDef (Term.erased, []) in
      let names = st.Term.faces.endpoints in
      compare_faces st names level maps left right (fun map left right ->
          let type_ =
            substitute_faces st names level map
              (Eval.instantiate st codomain proof)
          in
          (* A final local system can need its use to determine the face
             before the clauses are installed. Save the equation after
             endpoint substitution and proof application. Only a solving
             comparison may wait for that definition. *)
          let pending value =
            match Eval.force st value with
            | Term.VBlocked (_, _, blocker) ->
                Term.is_undefined blocker && settled st blocker <> Term.rigid
            | _ -> false
          in
          let depth = st.depth in
          match equate_argument st ~variable_type level type_ left right with
          | () -> ()
          | exception Term.Mismatch
            when defer_faces && (pending left || pending right) ->
              st.depth <- depth;
              postpone st Solve level left right)
      [@nontail]

(* [equate_argument] where neither function nor record eta applies. *)
and equate_neutral st ~(variable_type @ local) level type_ left_value
    right_value =
  match (left_value, right_value) with
  | _ when proposition st ~variable_type level type_ ->
      (* A proof may stand inside the evidence wrapper. *)
      let proof value =
        match Eval.force st value with
        | Term.VDef (id, [ Term.EApp inner ]) when id = Term.erased ->
            let inner = Eval.force_operand st inner in
            inner
        | value -> value
      in
      ignore (try_equate st level (proof left_value) (proof right_value))
  | Term.VRigid (left, _), Term.VRigid (right, _)
    when left >= 0 && left < level && right >= 0 && right < level
         && eta_unit_type st level type_ ->
      ()
  (* A neutral transport or a call stuck on a variable also inhabits
     the unique element. Keep calls waiting for a meta on the retry path. *)
  | Term.VRigid (variable, _), Term.VDef (id, _)
  | Term.VDef (id, _), Term.VRigid (variable, _)
    when id >= 0 && variable >= 0 && variable < level
         && eta_unit_type st level type_ ->
      ()
  | Term.VRigid (variable, _), Term.VBlocked (_, _, blocker)
  | Term.VBlocked (_, _, blocker), Term.VRigid (variable, _)
    when blocker = Term.rigid && variable >= 0 && variable < level
         && eta_unit_type st level type_ ->
      ()
  | Term.VRigid (head, left), Term.VRigid (other, right)
    when head = other && head >= 0 && head < level ->
      ignore
        (equate_spine st ~variable_type level (variable_type head) left right)
  | Term.VDef (head, left), Term.VDef (other, right)
  | Term.VBlocked (head, left, _), Term.VBlocked (other, right, _)
    when head = other
         &&
         match (left_value, right_value) with
         | Term.VBlocked (_, _, left), Term.VBlocked (_, _, right) ->
             left = Term.rigid && right = Term.rigid
         | _ -> true ->
      ignore
        (equate_spine st ~variable_type level
           (Term.global st head).Term.type_value left right)
  | Term.VCon (constructor, left), Term.VCon (other, right)
    when constructor = other ->
      let info = Term.constructor_info st constructor in
      let constructor_type =
        match Eval.force st type_ with
        | Term.VDef (data, spine) when data = info.Term.datatype ->
            let datatype = Term.datatype_info st data in
            if
              (not datatype.Term.defined)
              || info.parameters <> datatype.parameters
              || not (applied st (datatype.parameters + datatype.indices) spine)
            then raise Term.Mismatch;
            let rec parameters remaining type_ = function
              | _ when remaining = 0 -> type_
              | Term.EApp value :: rest -> (
                  let value = Eval.force_operand st value in
                  match Eval.force st type_ with
                  | Term.VPi (_, _, codomain) ->
                      parameters (remaining - 1)
                        (Eval.instantiate st codomain value)
                        rest
                  | _ -> raise Term.Mismatch)
              | _ -> raise Term.Mismatch
            in
            parameters info.parameters
              (Term.global st constructor).Term.type_value (List.rev spine)
        | _ -> raise Term.Mismatch
      in
      let rec fields count left right =
        match (left, right) with
        | [], [] when count = 0 -> constructor_type
        | a :: left, b :: right when count > 0 -> (
            let a = Eval.force_operand st a in
            let b = Eval.force_operand st b in
            Term.tick st;
            Term.enter st;
            let field = fields (count - 1) left right in
            match Eval.force st field with
            | Term.VPi (_, domain, codomain) ->
                let #(x, y) =
                  if constructor = st.Term.nat_suc then cancel_offsets st a b
                  else #(a, b)
                in
                equate_argument st ~variable_type level domain x y;
                let result = Eval.instantiate st codomain a in
                st.depth <- st.depth - 1;
                result
            | _ -> raise Term.Mismatch)
        | _ -> raise Term.Mismatch
      in
      if not (same st level (fields info.fields left right) type_) then
        raise Term.Mismatch
  | _ -> raise Term.Mismatch

(* Compare two spines of one head of type [type_], innermost argument
   first, and return the type of the applications. An irrelevant argument
   needs no comparison. *)
and equate_spine ?(defer_faces = false) st ~(variable_type @ local) level type_
    left right =
  match (left, right) with
  | [], [] -> type_
  | Term.EApp a :: left, Term.EApp b :: right -> (
      let a = Eval.force_operand st a in
      let b = Eval.force_operand st b in
      Term.tick st;
      Term.enter st;
      let type_ =
        equate_spine ~defer_faces st ~variable_type level type_ left right
      in
      match Eval.force st type_ with
      | Term.VPi (binder, domain, codomain) ->
          if not binder.Term.irrelevant then
            equate_argument ~defer_faces st ~variable_type level domain a b;
          let result = Eval.instantiate st codomain a in
          st.Term.depth <- st.depth - 1;
          result
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* The caller has checked that both values are types. Start with ordinary
   conversion, including solving the constructor's inferred parameters.
   A local family, a datatype, or under Cubical Agda a postulate can
   supply the argument types needed for eta comparison. *)
let equate_types st ~(variable_type @ local) level left right =
  match equate st level left right with
  | () -> ()
  | exception Term.Mismatch -> (
      let depth = st.Term.depth in
      let at_telescope ~defer_faces type_ left right =
        match
          Eval.force st
            (equate_spine ~defer_faces st ~variable_type level type_ left right)
        with
        | Term.VSort _ -> ()
        | _ -> raise Term.Mismatch
      in
      try
        match (Eval.force st left, Eval.force st right) with
        | Term.VRigid (head, left), Term.VRigid (other, right)
          when head = other && head >= 0 && head < level ->
            at_telescope ~defer_faces:false (variable_type head) left right
        | Term.VDef (id, left), Term.VDef (other, right) when id = other -> (
            let entry = Term.global st id in
            match entry.definition with
            | Term.Datatype _ ->
                at_telescope ~defer_faces:false entry.type_value left right
            (* Under Cubical Agda, a postulated type former such as [Sub]
               or [PathP] can take partial elements, which only the types
               compare where their faces hold. *)
            | Term.Axiom when st.faces.is_one >= 0 ->
                at_telescope ~defer_faces:true entry.type_value left right
            | _ -> raise Term.Mismatch)
        | _ -> raise Term.Mismatch
      with Term.Mismatch ->
        st.depth <- depth;
        raise Term.Mismatch)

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
        | Fits | Waits -> ())
    (List.rev st.Term.postponed)

(* Retry postponed equations until none makes progress. A definite failure
   returns the offending equation; undecided ones stay postponed. *)
let retry st =
  let failed = ref None in
  let progress = ref true in
  (* The entries belong to one pass. Each intervening comparison must
     leave the store and queue unchanged. The level, checking context and
     both operand identities must match, even for the same solved meta. *)
  let capacity = 8 in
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
          && seen equation completed (min capacity cursor - 1)
        then (
          Term.tick st;
          pass completed cursor rest)
        else
          let origin = st.origin and fuel = st.fuel in
          let before = st.solved
          and count = st.meta_count
          and queue = st.postponed in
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
    pass [||] 0 pending;
    progress :=
      st.solved <> solved || List.length st.postponed < List.length pending
  done;
  !failed

(* After eta-expanding a record variable, a use of a sibling field does
   not mention this field. A bare occurrence still uses the whole record. *)
let rec uses_field child index field = function
  | Term.Var other -> index = other
  | Term.Proj (Term.Proj (Term.Var source, parent, _), other, _)
    when source = index && parent = field -> (
      match child with None -> true | Some nested -> nested = other)
  | Term.Proj (Term.Var source, other, _) when source = index -> field = other
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> uses_field child (index + 1) field body
  | Term.Pi (binder, domain, body) ->
      Term.binder_uses (uses_field child index field) binder
      || uses_field child index field domain
      || uses_field child (index + 1) field body
  | Term.App (fn, argument) ->
      uses_field child index field fn || uses_field child index field argument
  | Term.Proj (record, _, _) -> uses_field child index field record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      uses_field child index field level
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

(* Once the ordinary equations have settled, try the remaining family
   equations by intersecting variable spines or inverting an eta record. *)
let try_stuck_family ?(projection = fun _ -> None) st =
  (* For [?f x y = ?f x z], a solution can only use the common slots.
     Require distinct bare variables on both sides, so neither repetition
     nor pattern matching can identify two different arguments. *)
  let intersect meta left right =
    let rec common (xs @ local) (ys @ local) @ local =
      match (xs, ys) with
      | x :: xs, y :: ys ->
          Term.tick st;
          exclave_ (x = y) :: common xs ys
      | _ -> []
    in
    if st.Term.metas.(meta).Term.kept || st.metas.(meta).Term.frozen then false
    else
      match
        (argument_heads st [] 0 true left, argument_heads st [] 0 true right)
      with
      | Variables (arity, xs, true), Variables (other, ys, true)
        when arity = other ->
          let solved = st.solved in
          narrow st meta arity (common xs ys) (fun keep -> keep);
          st.solved <> solved
      | _ -> false
  in
  let relevant field id =
    match projection id with
    | Some (data, index) when index = field && Term.eta_record st data ->
        let info = Term.datatype_info st data in
        info.Term.defined
        && field < Array.length info.projections
        && info.projections.(field) = id
        && not (Array.exists Fun.id info.irrelevant)
    | _ -> false
  in
  (* A binary motive may receive [p.snd.snd] and [q.snd.snd] while the
     result uses [p.fst], [q.fst] or [q.snd.fst]. Ordinary pruning can
     already have removed one unused record and its projection. Check
     both eta expansions, keeping the whole records in the pattern. *)
  let prune_nested level meta argument rest value =
    match Eval.force st argument with
    | Term.VRigid
        (source, [ Term.EProj (child, nested); Term.EProj (field, id) ])
      when relevant field id && relevant child nested -> (
        let drop other count rest =
          match argument_heads st [] 0 true rest with
          | Variables (arity, variables, true)
            when contains st source variables && contains st other variables ->
              let body = Eval.quote st level value in
              let absent slot =
                not (uses_field (Some child) (level - 1 - slot) field body)
              in
              if absent source && (count = 1 || absent other) then (
                let solved = st.solved in
                let rec keep n = exclave_
                  if n > 0 then true :: keep (n - 1)
                  else if count = 1 then [ false ]
                  else [ false; false ]
                in
                narrow st meta (arity + count) (keep arity) (fun x -> x);
                st.solved <> solved)
              else false
          | _ -> false
        in
        match rest with
        | Term.EApp arg :: tail -> (
            let arg = Eval.force_operand st arg in
            match Eval.force st arg with
            | Term.VRigid
                (other, [ Term.EProj (j, nested'); Term.EProj (i, id') ])
              when source <> other && field = i && child = j && nested = nested'
                   && id = id' ->
                drop other 2 tail
            | _ -> drop source 1 rest)
        | _ -> false)
    | _ -> false
  in
  (* Upstream expands projected variables before pruning. For a single
     field among variables, check its head after that expansion
     without constructing a new context or changing the result. *)
  let prune_field level meta spine source value =
    (* In [?m p F (snd p) = F (fst p)] the record belongs to the
       final argument, not to the rigid head of the result. *)
    let #(source, bare) =
      match (spine, value) with
      | Term.EApp argument :: _, Term.VRigid (_, [ Term.EApp _ ]) -> (
          let argument = Eval.force_operand st argument in
          match Eval.force st argument with
          | Term.VRigid (record, [ Term.EProj _ ]) -> #(record, true)
          | _ -> #(source, false))
      | _ -> #(source, false)
    in
    let rec absent = function
      | [ Term.EProj (field, id) ] ->
          relevant field id
          && not
               (uses_field None
                  (level - 1 - source)
                  field
                  (Eval.quote st level value))
      | [ Term.EProj (child, nested); Term.EProj (field, id) ]
        when relevant field id && relevant child nested ->
          (* In [?m g (g.snd.inv b) = g.snd.op a a], expanding the outer
             pair alone leaves [snd] on both sides. Expand its record too.
             A use of the whole [g.snd] still mentions [inv]. *)
          not
            (uses_field (Some child)
               (level - 1 - source)
               field
               (Eval.quote st level value))
      | _ :: rest ->
          Term.tick st;
          absent rest
      | [] -> false
    in
    let rec collect arity (keep @ local) whole projected spine @ local =
      match spine with
      | [] -> if whole && projected then exclave_ Some (arity, keep) else None
      | Term.EApp argument :: rest -> (
          let argument = Eval.force_operand st argument in
          Term.tick st;
          match Eval.force st argument with
          | Term.VRigid (variable, []) ->
              exclave_
              collect (arity + 1) (true :: keep)
                (whole || variable = source)
                projected rest
          | Term.VRigid (variable, ([ Term.EProj _ ] as field))
            when bare && arity = 0 && variable = source && absent field ->
              exclave_ collect (arity + 1) (false :: keep) whole true rest
          | Term.VRigid (variable, Term.EApp _ :: rest_of_field)
            when (not projected) && variable = source && absent rest_of_field ->
              exclave_ collect (arity + 1) (false :: keep) whole true rest
          | _ -> None)
      | Term.EProj _ :: _ -> None
    in
    match collect 0 [] false false spine with
    | None -> false
    | Some (arity, keep) ->
        let solved = st.solved in
        narrow st meta arity keep (fun keep -> keep);
        st.solved <> solved
  in
  let rec field_variables = function
    | [] -> Some []
    | field :: rest -> (
        let field = Eval.force_operand st field in
        Term.tick st;
        match (Eval.force st field, field_variables rest) with
        | Term.VRigid (variable, []), Some variables ->
            Some (variable :: variables)
        | _ -> None)
  in
  let invertible_record constructor =
    let info = Term.constructor_info st constructor in
    Term.eta_record st info.Term.datatype
    && not
         (Array.exists Fun.id
            (Term.datatype_info st info.datatype).Term.irrelevant)
  in
  (* In [?m p (f .op (x .a) , g .op (x .b)) = p .a] neither
     component of the eta pair can supply a projection of [p].
     Invert the unique bare [p] if the remaining variables and all
     the observations in that pair are independent of it. Likewise,
     in [?m p q p.snd q.snd = p.fst] neither second field supplies
     the first. Require sibling fields of the same relevant eta record. *)
  let project_input meta spine source field id =
    let observation value =
      Term.tick st;
      match Eval.force st value with
      | Term.VRigid (r, [ Term.EApp arg; Term.EProj _ ]) when r <> source -> (
          let arg = Eval.force_operand st arg in
          match Eval.force st arg with
          | Term.VRigid (s, [ Term.EProj _ ]) -> s <> source
          | _ -> false)
      | _ -> false
    in
    let rec collect info slot at seen = function
      | [] ->
          seen && at >= 0
          && install st meta slot (Term.Proj (Term.Var at, field, id))
      | Term.EProj _ :: _ -> false
      | Term.EApp arg :: rest -> (
          let arg = Eval.force_operand st arg in
          Term.tick st;
          match Eval.force st arg with
          | Term.VRigid (r, []) when r <> source ->
              collect info (slot + 1) at seen rest
          | Term.VRigid (_, []) when at < 0 ->
              collect info (slot + 1) slot seen rest
          | Term.VRigid (_, [ Term.EProj (other, projection) ])
            when other <> field
                 && other < Array.length info.Term.projections
                 && info.projections.(other) = projection
                 && not (Term.irrelevant_field info other) ->
              collect info (slot + 1) at true rest
          | Term.VCon (c, fs)
            when (not seen) && invertible_record c && fs <> []
                 && List.compare_length_with fs
                      (Term.constructor_info st c).Term.fields
                    = 0
                 && List.for_all
                      (fun field ->
                        let field = Eval.force_operand st field in
                        observation field)
                      fs ->
              collect info (slot + 1) at true rest
          | _ -> false)
    in
    match projection id with
    | Some (data, index) when index = field && Term.eta_record st data ->
        let info = Term.datatype_info st data in
        info.Term.defined
        && field < Array.length info.projections
        && info.projections.(field) = id
        && (not (Term.irrelevant_field info field))
        && collect info 0 (-1) false spine
    | _ -> false
  in
  let eta_pair first =
    match projection first with
    | Some (data, 0) when Term.eta_record st data ->
        let info = Term.datatype_info st data in
        if
          info.Term.defined
          && Array.length info.projections = 2
          && info.projections.(0) = first
          && not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1)
        then Some info
        else None
    | _ -> None
  in
  let force op = Eval.force st (Eval.force_operand st op) in
  let same_arg a b =
    Term.tick st;
    match (a, b) with
    | Term.EApp a, Term.EApp b -> (
        match (force a, force b) with
        | Term.VRigid (x, []), Term.VRigid (y, []) -> x = y
        | _ -> false)
    | _ -> false
  in
  (* A narrowed head can leave just the equations [fst (?f Γ) = x]
     and [snd (?f Γ) = y]. Use the pair only when both observations are
     on the same variable spine. If both right sides project the same
     fields of a single variable, record eta recovers that variable.
     Ordinary assignment checks scope in either case. *)
  let complete_pair level meta args first x =
    match eta_pair first with
    | None -> false
    | Some info ->
        let sibling left right =
          match (Eval.force st left, Eval.force st right) with
          | Term.VFlex (other, Term.EProj (1, second) :: rest), y
            when other = meta
                 && second = info.Term.projections.(1)
                 && List.equal same_arg args rest -> (
              match (x, y) with
              | Term.VRigid (_, []), Term.VRigid (_, []) ->
                  assign st level meta args
                    (Term.VCon
                       ( info.constructors.(0),
                         [ { Term.operand_raw = y }; { Term.operand_raw = x } ]
                       ))
              | ( Term.VRigid (a, [ Term.EProj (0, p) ]),
                  Term.VRigid (b, [ Term.EProj (1, q) ]) )
                when a = b && p = first && q = second ->
                  assign st level meta args (Term.VRigid (a, []))
              | _ -> false)
          | _ -> false
        in
        List.exists
          (fun (p : Term.postponed) ->
            Term.tick st;
            p.Term.level = level
            && (not (waits_on_guard st p))
            && (sibling p.left p.right || sibling p.right p.left))
          st.postponed
  in
  (* In [?B Γ (a , x) = A] or [?B Γ (a , x) z = A], the solution
     can depend on a unique parameter of Γ independent of the fields
     and of any trailing variable. Keep the original positions in Γ. *)
  let independent level meta value ~extra constructor fields args =
    if
      (not (invertible_record constructor))
      || List.compare_length_with fields
           (Term.constructor_info st constructor).Term.fields
         <> 0
    then false
    else
      match field_variables fields with
      | None -> false
      | Some variables -> (
          match Rename.invert st args with
          | None -> false
          | Some (arity, map) ->
              let rec remove_fields (map @ local) = exclave_
                match map with
                | [] -> []
                | (key, _) :: rest when List.mem key variables ->
                    remove_fields rest
                | entry :: rest -> entry :: remove_fields rest
              in
              let width = arity + extra in
              install st meta width
                (Rename.rename st meta width level (remove_fields map) value))
  in
  (* A pair eliminator can leave [?B Γ (fst (f Γ)) (snd (f Γ)) z = T]
     while [f] is being defined. Both projections contain a variable of
     Γ absent from T. Without this pruning witness the motive is ambiguous.
     Before committing, check it against the other equation from the
     eliminator's body, where the two fields are independent variables. *)
  let projected_call level meta spine value =
    let confirms body args left right =
      match Eval.force st left with
      | Term.VFlex
          (id, (Term.EApp _ :: Term.EApp y :: Term.EApp x :: prefix as spine))
        when id = meta && List.equal same_arg args prefix -> (
          match (force x, force y) with
          | Term.VRigid (a, []), Term.VRigid (b, [])
            when a = level - 1 && b = level ->
              let env =
                List.map
                  (function Term.EApp op -> op | Term.EProj _ -> raise Exit)
                  spine
              in
              same st (level + 1) (Eval.eval st env body) right
          | _ -> false)
      | _ -> false
    in
    match spine with
    | Term.EApp z :: Term.EApp y :: Term.EApp x :: args -> (
        match (force z, force x, force y) with
        | ( Term.VRigid (fresh, []),
            Term.VBlocked (f, Term.EProj (0, p) :: xs, i),
            Term.VBlocked (g, Term.EProj (1, q) :: ys, j) )
          when fresh = level - 1
               && f >= 0 && f = g && i = j
               && i = Term.undefined f
               && st.operand_capture = None
               && (not (contains st meta st.preserved_meta_scopes))
               && clause_neutral st f
               && (not (Eval.rewriting_active st))
               && List.equal same_arg args xs
               && List.equal same_arg args ys -> (
            match (eta_pair p, argument_heads st [] 0 true args) with
            | Some info, Variables (_, variables, true)
              when info.Term.projections.(1) = q
                   && not (contains st fresh variables) -> (
                match Rename.invert st args with
                | None -> false
                | Some (arity, map) ->
                    let width = arity + 3 in
                    let map = stack_ ((fresh, width - 1) :: map) in
                    let body = Rename.rename st meta width level map value in
                    let used = Rename.free_variables width body in
                    contains st (width - 1) used
                    && List.compare_length_with used arity <= 0
                    && List.exists
                         (fun (eq : Term.postponed) ->
                           Term.tick st;
                           eq.level = level + 1
                           && (not (waits_on_guard st eq))
                           && (confirms body args eq.left eq.right
                              || confirms body args eq.right eq.left))
                         st.postponed
                    && install st meta width body)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* Both projections can supply a pair under an applied head, as in
     [?D Γ (fst t) (snd t) k = Σ (C t) (Q t k)]. Include trailing
     variables in the inverse, even when they follow the two projections.
     Lossy inference can retain a call around either projection. Read
     the already computed field as [Rename.invert] does, while leaving
     the full spine intact for the distinctness and scope checks. *)
  let rec reconstruct_pair level meta spine value = function
    | Term.EApp
        {
          Term.operand_raw =
            ( Term.VRigid (a, [ Term.EProj (i, p) ])
            | Term.VCall (_, _, Term.VRigid (a, [ Term.EProj (i, p) ])) );
        }
      :: Term.EApp
           {
             Term.operand_raw =
               ( Term.VRigid (b, [ Term.EProj (j, q) ])
               | Term.VCall (_, _, Term.VRigid (b, [ Term.EProj (j, q) ])) );
           }
      :: _
      when a = b
           &&
           match value with
           | Term.VRigid (source, []) -> source = a
           | Term.VRigid (_, Term.EApp _ :: _) | Term.VPi _ -> true
           | Term.VCon
               (outer, [ { Term.operand_raw = Term.VRigid (source, []) } ]) ->
               source = a && (Term.constructor_info st outer).Term.fields = 1
           | Term.VBlocked (_, Term.EProj _ :: _, _) -> true
           | Term.VDef (id, _) -> id <> Term.erased
           | _ -> false ->
        let expand fst snd =
          match eta_pair fst with
          | Some info when info.Term.projections.(1) = snd -> (
              match Rename.invert st spine with
              | Some (arity, map) ->
                  let body =
                    Rename.rename_pair st meta arity level map ~source:a
                      ~constructor:info.constructors.(0) value
                  in
                  install st meta arity body
              | None -> false)
          | _ -> false
        in
        if i = 1 && j = 0 then expand q p else i = 0 && j = 1 && expand p q
    | Term.EApp { Term.operand_raw = Term.VRigid (_, []) } :: rest
      when match value with
           | Term.VDef _ | Term.VRigid (_, Term.EApp _ :: _) | Term.VPi _ ->
               true
           | _ -> false ->
        Term.tick st;
        reconstruct_pair level meta spine value rest
    | _ -> false
  in
  (* In [?g Γ (pair (p x) (q x)) = x] the argument stores both
     projections in one record. Expand x by eta, in declaration order,
     then let ordinary pattern inversion project the packed argument.
     Its inverse must still account for the entire spine. *)
  let unpack_pair level meta spine source constructor first second =
    let expand p q =
      match eta_pair p with
      | Some info when info.Term.projections.(1) = q ->
          let field index id =
            Term.VRigid (source, [ Term.EProj (index, id) ])
          in
          assign st level meta spine
            (Term.VCon
               ( info.constructors.(0),
                 [
                   { Term.operand_raw = field 1 q };
                   { Term.operand_raw = field 0 p };
                 ] ))
      | _ -> false
    in
    (Term.constructor_info st constructor).Term.fields = 2
    && invertible_record constructor
    &&
    match (Eval.force st first, Eval.force st second) with
    | ( Term.VRigid (a, [ Term.EProj (i, p) ]),
        Term.VRigid (b, [ Term.EProj (j, q) ]) )
      when a = source && b = source ->
        if i = 0 && j = 1 then expand p q else i = 1 && j = 0 && expand q p
    | _ -> false
  in
  let candidate level meta spine value =
    if st.metas.(meta).Term.kept || st.metas.(meta).Term.frozen then false
    else
      (* [reconstruct_pair] and the arms below look through operands of
         both. *)
      let spine = Eval.observed_spine st spine in
      let value = Eval.observed st value in
      match (spine, value) with
      | ( Term.EProj (0, first) :: args,
          (Term.VRigid (_, ([] | [ Term.EProj (0, _) ])) as x) ) ->
          complete_pair level meta args first x
      | _ when reconstruct_pair level meta spine value spine -> true
      | ( Term.EApp
            { Term.operand_raw = Term.VCon (constructor, [ second; first ]) }
          :: _,
          Term.VRigid (source, []) )
        when let second = Eval.force_operand st second in
             let first = Eval.force_operand st first in
             unpack_pair level meta spine source constructor first second ->
          true
      | ( Term.EApp arg :: rest,
          ( Term.VDef _ | Term.VCon _ | Term.VBlocked _ | Term.VRigid _
          | Term.VPi _ ) )
        when let arg = Eval.force_operand st arg in
             prune_nested level meta arg rest value ->
          true
      | _, Term.VBlocked (_, _, blocker) when blocker = Term.rigid ->
          projected_call level meta spine value
      | _, Term.VRigid (source, (_ :: _ as elims)) -> (
          (match elims with
          | Term.EApp _ :: _ ->
              restrict_datatype_arguments ~projection st level meta spine value
          | _ -> false)
          || prune_field level meta spine source value
          ||
          match elims with
          | [ Term.EProj (field, id) ] ->
              project_input meta spine source field id
          | _ -> false)
      (* Ordinary solving already follows rigid type constructors, but
         only this retry knows which of their arguments are applications
         of a record projection. The family can be nested under a sum. *)
      | _, Term.VDef (_, _ :: _)
        when restrict_datatype_arguments ~projection st level meta spine value
        ->
          true
      | ( Term.EApp argument :: rest,
          (Term.VDef _ | Term.VPi _ | Term.VRigid (_, [])) ) -> (
          let argument = Eval.force_operand st argument in
          match (Eval.force st argument, value) with
          (* A single-field eta projection can supply its whole record. *)
          | ( (Term.VRigid (source, [ Term.EProj (0, id) ]) as field),
              Term.VRigid (variable, []) )
            when source = variable -> (
              match projection id with
              | Some (data, 0) when Term.eta_record st data ->
                  let info = Term.datatype_info st data in
                  info.Term.defined
                  && Array.length info.projections = 1
                  && info.projections.(0) = id
                  && (not (Term.irrelevant_field info 0))
                  && assign st level meta spine
                       (Term.VCon
                          ( info.constructors.(0),
                            [ { Term.operand_raw = field } ] ))
              | _ -> false)
          | Term.VCon (constructor, fields), result
            when match result with
                 | Term.VRigid (_, []) -> true
                 | Term.VDef (data, _) when data <> Term.erased -> (
                     match (Term.global st data).Term.definition with
                     | Term.Datatype _ -> true
                     | _ -> false)
                 | _ -> false ->
              independent level meta value ~extra:1 constructor fields rest
          | Term.VRigid (last, []), Term.VRigid (source, []) when last <> source
            -> (
              match rest with
              | Term.EApp record :: args -> (
                  let record = Eval.force_operand st record in
                  match Eval.force st record with
                  | Term.VCon (constructor, (_ :: _ as fields)) ->
                      independent level meta value ~extra:2 constructor fields
                        args
                  | _ -> false)
              | _ -> false)
          | Term.VRigid (source, [ Term.EProj (field, _) ]), Term.VPi _
            when field < 4096
                 && List.exists
                      (function
                        | Term.EApp
                            { Term.operand_raw = Term.VRigid (whole, []) } ->
                            whole = source
                        | _ -> false)
                      rest -> (
              (* Prefer the explicit field argument when the result can be
                 renamed without referring to the whole record. *)
              match Rename.invert st rest with
              | None -> false
              | Some (arity, map) ->
                  let rec remove_record (map @ local) = exclave_
                    match map with
                    | [] -> []
                    | (key, _) :: rest when key = source -> remove_record rest
                    | entry :: rest -> entry :: remove_record rest
                  in
                  let map =
                    stack_
                      ((Rename.projected_key source field, arity)
                      :: remove_record map)
                  in
                  install st meta (arity + 1)
                    (Rename.rename st meta (arity + 1) level map value))
          | _ -> false)
      | _ -> false
  in
  let rec search = function
    | [] -> false
    | equation :: rest when waits_on_guard st equation ->
        Term.tick st;
        search rest
    | equation :: rest ->
        Term.tick st;
        let depth = st.depth in
        let solved =
          try
            match
              (Eval.force st equation.Term.left, Eval.force st equation.right)
            with
            | Term.VFlex (meta, left), Term.VFlex (other, right)
              when meta = other ->
                intersect meta left right
            | Term.VFlex (meta, spine), value | value, Term.VFlex (meta, spine)
              ->
                candidate equation.level meta spine value
            | _ -> false
          with Exit | Term.Mismatch ->
            st.depth <- depth;
            false
        in
        solved || search rest
  in
  search st.postponed [@nontail]

let level_leq st level left right =
  convertible st level (Eval.level_maximum st left right) right

(* An inequality [a ≤ ?b] can be solved without fixing [?b] to its smallest
   value. The remaining part of its level can still be solved by an equality
   or another lower bound. The assignment uses the existing scope check. *)
let constrain_level_leq st level left right =
  let maximum = Eval.level_maximum st left right in
  if not (convertible st level maximum right) then
    let constant, atoms = Eval.level_view st right in
    let flexible, rigid =
      List.partition (function Term.VFlex _, _ -> true | _ -> false) atoms
    in
    let slack =
      match flexible with
      | [ (Term.VFlex (meta, spine), 0) ]
        when (not (Term.meta_frozen st meta || st.Term.metas.(meta).kept))
             && List.for_all (function Term.EApp _ -> true | _ -> false) spine
             && ((constant = 0 && rigid = [])
                ||
                let pending id = not (Term.meta_frozen st id) in
                not
                  (Eval.readback_has_meta st level pending left
                  || Eval.readback_has_meta st level pending
                       (Eval.level_make constant rigid))) ->
          let arity = List.length spine in
          trial ~commit:true st (fun () ->
              let lower = st.Term.metas.(meta).birth in
              let tail =
                Term.fresh_meta_born ~default_level_arity:arity st lower
              in
              let bound =
                Eval.level_maximum st left (Term.VFlex (tail, spine))
              in
              if not (assign st level meta spine bound) then raise Term.Mismatch)
      | _ -> Different
    in
    if slack <> Fits then equate st level maximum right

(* Upstream's [leqSort]. The strict universes are above the fibrant ones
   at the same level, and [IUniv] is below the strict universes only.
   [Prop ℓ ≤ Set ℓ] and [Propω ≤ Setω], but no Set is below [Propω]. *)
let compare_sorts ~omega_in_omega levels left right =
  match (left, right) with
  | (Term.VUniverse left | Term.VProposition left), Term.VUniverse right ->
      levels left right
  | Term.VProposition left, Term.VProposition right -> levels left right
  | ( (Term.VUniverse left | Term.VProposition left | Term.VStrict left),
      Term.VStrict right ) ->
      levels left right
  | (Term.VOmega left | Term.VProposition_omega left), Term.VOmega right
  | Term.VProposition_omega left, Term.VProposition_omega right ->
      left <= right || omega_in_omega
  | ( (Term.VOmega left | Term.VStrict_omega left | Term.VProposition_omega left),
      Term.VStrict_omega right ) ->
      left <= right || omega_in_omega
  | (Term.VUniverse _ | Term.VProposition _), Term.VOmega _
  | Term.VProposition _, Term.VProposition_omega _ ->
      true
  | ( (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _),
      Term.VStrict_omega _ ) ->
      true
  | ( Term.VInterval_universe,
      (Term.VInterval_universe | Term.VStrict _ | Term.VStrict_omega _) ) ->
      true
  | Term.VLevel_universe, Term.VLevel_universe -> true
  (* [SizeUniv] is related to no other sort. *)
  | Term.VSize_universe, Term.VSize_universe -> true
  | _ -> false

let sort_leq st level left right =
  compare_sorts ~omega_in_omega:st.Term.omega_in_omega (level_leq st level) left
    right

let constrain_sort_leq st level left right =
  if
    not
      (compare_sorts ~omega_in_omega:st.Term.omega_in_omega
         (fun left right ->
           constrain_level_leq st level left right;
           true)
         left right)
  then raise Term.Mismatch

(* An equation encoding a level inequality is [a ⊔ b = b]. A missing
   level mentioned only on the maximum side has zero as a solution of
   that bound. Other kinds of pending constraints can determine it. *)
let level_can_default st id =
  let upper_bound level lower upper =
    let is_level = function Term.VLevel _ -> true | _ -> false in
    (not (Eval.readback_has_meta st level (( = ) id) upper))
    && is_level (Eval.force st lower)
    && level_leq st level upper lower
  in
  (not
     (Term.meta_frozen st id || Term.meta_solved st id
    || st.Term.metas.(id).kept))
  && List.for_all
       (fun (constraint_ : Term.postponed) ->
         Term.tick st;
         let { Term.level; left; right; guarded; _ } = constraint_ in
         let mentions = Eval.readback_has_meta st level (( = ) id) in
         (not (mentions left || mentions right))
         || (not guarded)
            && (upper_bound level left right || upper_bound level right left))
       st.postponed

let default_level_arity st id = st.Term.metas.(id).default_level_arity

let default_level st id arity =
  ignore (install st id arity (Term.Def Term.level_zero))

let is_level_equation st (equation : Term.postponed) =
  let level value =
    match Eval.force st value with
    | Term.VLevel _ -> true
    | Term.VFlex (id, _) -> default_level_arity st id >= 0
    | _ -> false
  in
  (not equation.guarded) && (level equation.left || level equation.right)

(* The solving steps of upstream's [leqLevel], applied before a universe
   check. A comparison [a ≤ b] is split and shifted down as upstream does:
   a maximum below a single component compares each of its components,
   and a common offset is subtracted from both sides. A component below
   [0] must be [0], so a metavariable there is solved, unless [open_sort]
   holds of it: such a level stands for an unknown sort, upstream's sort
   metavariable, whose universe check waits. The comparison itself is
   still decided by [level_leq], which this never weakens: every step
   only assigns a metavariable a value the order forces. *)
let rec solve_level_leq ~open_sort st level left right =
  Term.tick st;
  let ((left_constant, left_atoms) as left_view) = Eval.level_view st left in
  let ((_, right_atoms) as right_view) = Eval.level_view st right in
  (* Upstream's [levelMaxView]: a closed component appears only when it is
     positive or the level has no atoms. *)
  let components (constant, atoms) =
    List.length atoms + if constant > 0 || atoms = [] then 1 else 0
  in
  let lower_bound (constant, atoms) =
    List.fold_left (fun bound (_, offset) -> max bound offset) constant atoms
  in
  (* Upstream's [levelPlusView]: the offset every component shares. *)
  let shared (constant, atoms) =
    match atoms with
    | [] -> constant
    | _ ->
        let least =
          List.fold_left
            (fun least (_, offset) -> min least offset)
            max_int atoms
        in
        if constant > 0 then min constant least else least
  in
  let neutral (atom, _) =
    match Eval.force st atom with Term.VRigid _ -> true | _ -> false
  in
  match (left_view, right_view) with
  | (0, []), _ -> ()
  | _, (0, []) ->
      List.iter
        (fun (atom, offset) ->
          let open_atom =
            match Eval.force st atom with
            | Term.VFlex (meta, _) -> open_sort meta
            | _ -> false
          in
          if offset = 0 && not open_atom then
            ignore (try_equate st level atom Term.zero_level))
        left_atoms
  | (_, []), _ when left_constant <= lower_bound right_view -> ()
  | _
    when List.for_all neutral right_atoms
         && lower_bound left_view > lower_bound right_view ->
      ()
  | _ when components left_view > 1 && components right_view = 1 ->
      if left_constant > 0 then
        solve_level_leq ~open_sort st level
          (Term.VLevel (left_constant, []))
          right;
      List.iter
        (fun (atom, offset) ->
          solve_level_leq ~open_sort st level
            (Eval.level_shift st atom offset)
            right)
        left_atoms
  | _ ->
      let shift = min (shared left_view) (shared right_view) in
      if shift > 0 then
        let lower (constant, atoms) =
          Eval.level_make
            (max 0 (constant - shift))
            (List.map (fun (atom, offset) -> (atom, offset - shift)) atoms)
        in
        solve_level_leq ~open_sort st level (lower left_view) (lower right_view)

(* Solve what [sort_leq] would require of the levels of two sorts. *)
let solve_sort_leq ~open_sort st level left right =
  let (_ : bool) =
    compare_sorts ~omega_in_omega:st.Term.omega_in_omega
      (fun left right ->
        solve_level_leq ~open_sort st level left right;
        true)
      left right
  in
  ()

let[@zero_alloc strict] outer_level_atom level (value @ local) =
  match value with
  | Term.VRigid (slot, []) -> slot < level
  | Term.VFlex (_, []) -> true
  | _ -> false

let[@zero_alloc strict] rec outer_level_atoms level (atoms @ local) =
  match atoms with
  | [] -> true
  | (atom, _) :: rest ->
      outer_level_atom level atom && outer_level_atoms level rest

let eval_strengthened st level term =
  let rec environment count =
    if count < 0 then []
    else
      { Term.operand_raw = Term.VRigid (count, []) } :: environment (count - 1)
  in
  Eval.eval st
    ({ Term.operand_raw = Term.zero_level } :: environment (level - 1))
    term

let strengthen_level st level value =
  eval_strengthened st level (Eval.quote st (level + 1) value)

let strengthen_codomain_level st level value =
  let value = Eval.force st value in
  let independent =
    match value with
    | Term.VLevel (_, atoms) -> outer_level_atoms level atoms
    | atom -> outer_level_atom level atom
  in
  (* Absolute levels of bare outer variables survive removing the
     innermost binder. Their maximum already belongs to the outer scope. *)
  if independent then Some value
  else
    let term = Eval.quote st (level + 1) value in
    if Term.free_in 0 term then None else Some (eval_strengthened st level term)

(* The sort of a function type whose codomain sort lives under the bound
   variable. A codomain level that depends on that variable has no finite
   level, so the function type lives in Setω, or Propω for a family of
   propositions. As upstream's [funUniv], the kind is the codomain's. *)
let rec pi_sort st level domain codomain =
  let strict = function
    | Term.VStrict _ | Term.VStrict_omega _ -> true
    | _ -> false
  in
  let omega = function
    | Term.VOmega index
    | Term.VStrict_omega index
    | Term.VProposition_omega index ->
        index
    | _ -> 0
  in
  (* As [funUniv], a function type has the kind of its codomain's sort
     unless either side is strict. *)
  let omega_sort index =
    if strict domain || strict codomain then Term.VStrict_omega index
    else
      match codomain with
      | Term.VProposition _ | Term.VProposition_omega _ ->
          Term.VProposition_omega index
      | _ -> Term.VOmega index
  in
  match (domain, codomain) with
  (* A function from sizes has the sort of its codomain, and a function
     from a small sort into sizes is a size function. *)
  | ( Term.VSize_universe,
      (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _) ) ->
      pi_sort st level (Term.VUniverse Term.zero_level) codomain
  | Term.VSize_universe, codomain -> codomain
  | ( ( Term.VUniverse _ | Term.VProposition _ | Term.VStrict _
      | Term.VInterval_universe | Term.VLevel_universe ),
      Term.VSize_universe ) ->
      Term.VSize_universe
  | ( ( Term.VOmega index
      | Term.VStrict_omega index
      | Term.VProposition_omega index ),
      Term.VSize_universe ) ->
      omega_sort index
  (* Upstream's [funSort]: [IUniv] behaves like [SSet], except that
     functions from the interval into a universe stay in that universe. *)
  | Term.VInterval_universe, Term.VInterval_universe ->
      Term.VStrict Term.zero_level
  | ( Term.VInterval_universe,
      (Term.VUniverse right | Term.VProposition right | Term.VStrict right) )
    -> (
      match strengthen_codomain_level st level right with
      | Some right -> (
          match codomain with
          | Term.VUniverse _ -> Term.VUniverse right
          | Term.VProposition _ -> Term.VProposition right
          | _ -> Term.VStrict right)
      | None -> Term.VStrict_omega 0)
  | ( Term.VInterval_universe,
      ( Term.VOmega index
      | Term.VStrict_omega index
      | Term.VProposition_omega index ) )
  | ( ( Term.VOmega index
      | Term.VStrict_omega index
      | Term.VProposition_omega index ),
      Term.VInterval_universe ) ->
      Term.VStrict_omega index
  | ( (Term.VUniverse left | Term.VProposition left | Term.VStrict left),
      Term.VInterval_universe ) ->
      Term.VStrict left
  | (Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _), _
  | _, (Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _) ->
      omega_sort (max (omega domain) (omega codomain))
  (* Among small sorts, only LevelUniv can quantify into LevelUniv.
     Quantifying over LevelUniv into an ordinary universe yields an omega. *)
  | Term.VLevel_universe, Term.VLevel_universe -> Term.VLevel_universe
  | _, Term.VLevel_universe | Term.VLevel_universe, Term.VInterval_universe ->
      raise Term.Invalid_function_sort
  | ( Term.VLevel_universe,
      (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _) ) ->
      omega_sort 0
  | ( (Term.VUniverse left | Term.VProposition left | Term.VStrict left),
      (Term.VUniverse right | Term.VProposition right | Term.VStrict right) )
    -> (
      match strengthen_codomain_level st level right with
      | Some right -> (
          let level = Eval.level_maximum st left right in
          if strict domain || strict codomain then Term.VStrict level
          else
            match codomain with
            | Term.VProposition _ -> Term.VProposition level
            | _ -> Term.VUniverse level)
      | None -> omega_sort 0)

let successor_sort st = function
  | Term.VUniverse level | Term.VProposition level ->
      Term.VUniverse (Eval.level_successor st level)
  | Term.VOmega level | Term.VProposition_omega level -> Term.VOmega (level + 1)
  | Term.VStrict level -> Term.VStrict (Eval.level_successor st level)
  | Term.VStrict_omega level -> Term.VStrict_omega (level + 1)
  | Term.VInterval_universe -> Term.VStrict (Term.VLevel (1, []))
  | Term.VLevel_universe -> Term.VUniverse (Term.VLevel (1, []))
  | Term.VSize_universe -> Term.VOmega 0
