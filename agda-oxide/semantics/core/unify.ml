open Term
open Eval
open Rename

let set_solution st meta value =
  let cell = st.metas.(meta) in
  (match st.solution_trail with
  | None -> ()
  | Some trail -> st.solution_trail <- Some ((meta, cell.solution) :: trail));
  cell.solution <- Some value;
  st.solved <- st.solved + 1

let rec contains st variable (heads @ local) =
  match heads with
  | [] -> false
  | head :: rest ->
      tick st;
      head = variable || contains st variable rest

type argument_heads =
  | Variables of int * int list * bool
  | Rigidly_blocked_argument
  | Unsupported_argument

(* Prepending the heads puts the outermost argument first. *)
let rec argument_heads st (heads @ local) arity pattern spine @ local =
  match spine with
  | [] -> exclave_ Variables (arity, heads, pattern)
  | EApp argument :: rest -> (
      tick st;
      match force st argument with
      | VRigid (variable, eliminations) ->
          let pattern =
            pattern && eliminations = [] && not (contains st variable heads)
          in
          exclave_
          argument_heads st (variable :: heads) (arity + 1) pattern rest
      | VBlocked (_, _, blocker) when blocker = rigid ->
          Rigidly_blocked_argument
      | _ -> Unsupported_argument)
  | EProj _ :: _ -> Unsupported_argument

(* One binder for every lambda of a solution: solutions are retained. *)
let solution_binder = explicit "x"
let max_polarity_arguments = Sys.int_size - 1

let rec application_head = function
  | App (fn, _) -> application_head fn
  | head -> head

let read_solution st size term =
  let env = List.init size (fun index -> VRigid (size - 1 - index, [])) in
  quote st size (eval st env term)

(* [term] under [size] variables, with each solved metavariable replaced by
   its solution. Every prefix of a call has the same head, so inspect it
   once. Only arguments and other subterms can introduce new heads. *)
let rec instantiate_solved st size term =
  match application_head term with
  | Meta meta when meta_solved st meta -> read_solution st size term
  | _ -> instantiate_arguments st size term

and instantiate_arguments st size term =
  match term with
  | Var _ | Def _ | Con _ | Meta _ | Lit _
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      term
  | Lam (binder, body) -> Lam (binder, instantiate_solved st (size + 1) body)
  | Pi (binder, domain, body) ->
      Pi
        ( map_binder_terms (instantiate_solved st size) binder,
          instantiate_solved st size domain,
          instantiate_solved st (size + 1) body )
  | App (fn, argument) ->
      let argument' = instantiate_solved st size argument in
      let fn' = instantiate_arguments st size fn in
      if fn' == fn && argument' == argument then term else App (fn', argument')
  | Proj (record, field, projection) ->
      Proj (instantiate_solved st size record, field, projection)
  | Sort (Universe level) -> Sort (Universe (instantiate_solved st size level))
  | Sort (Proposition level) ->
      Sort (Proposition (instantiate_solved st size level))
  | Sort (Strict level) -> Sort (Strict (instantiate_solved st size level))

(* A function with one clause and no match only renames its result; upstream
   [reduceHead] unfolds such aliases. *)
let rec alias_body arity = function
  | Bind rest -> alias_body (arity + 1) rest
  | Body body -> Some (arity, body)
  | _ -> None

(* An alias can bind parameters in the clause or in its right-hand side. *)
let rec alias_parameters count = function
  | Lam (_, body) -> alias_parameters (count + 1) body
  | body -> (count, body)

(* A lifted let is applied to its entire context. Follow one plain
   alias only when every parameter has a corresponding argument. *)
let alias_arguments st callee call =
  let rec collect count arguments tree call =
    tick st;
    match (tree, call) with
    | Bind rest, App (fn, argument) when count < max_polarity_arguments ->
        collect (count + 1) (argument :: arguments) rest fn
    | Body _, Def _ -> Some arguments
    | _ -> None
  in
  match global st callee with
  | {
   sealed = false;
   definition = Function { tree = Some (Bind _ as tree); builtin = None; _ };
   _;
  }
    when rewrite_rules_for st callee = [] ->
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
  match (global st id).definition with
  | Function { tree = Some tree; builtin = None; _ } ->
      let used = ref 0 and patterns = ref max_int in
      let mark mask = used := !used lor mask in
      (* Every argument counts for a slot the tree does not bind. *)
      let slot slots index =
        match List.nth_opt slots index with Some mask -> mask | None -> -1
      in
      let rec mentions slots depth mask = function
        | Var index ->
            if index >= depth then mask lor slot slots (index - depth) else mask
        | Def _ | Con _ | Lit _
        | Sort
            ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
            | Level_universe | Size_universe ) ->
            mask
        | Meta meta as term ->
            if meta_solved st meta then solved slots depth mask term else mask
        | Lam (_, body) -> mentions slots (depth + 1) mask body
        | Pi (_, domain, body) ->
            mentions slots (depth + 1) (mentions slots depth mask domain) body
        | App _ as call -> (
            (* Only recursion and saturated aliases need argument positions. *)
            match application_head call with
            | Def callee when callee = id ->
                recursive slots depth mask 0 (snd (spine_view [] call))
            | Def callee when aliases && callee >= 0 -> (
                match alias_arguments st callee call with
                | Some arguments ->
                    let unused = compute_nonvariant ~aliases:false st callee in
                    forwarded slots depth mask unused arguments
                | None -> mentions_spine slots depth mask call)
            | Meta meta when meta_solved st meta -> solved slots depth mask call
            | _ -> mentions_spine slots depth mask call)
        | Proj (record, _, _)
        | Sort (Universe record | Proposition record | Strict record) ->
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
        | App (fn, argument) ->
            mentions slots depth (mentions_spine slots depth mask fn) argument
        | head -> mentions slots depth mask head
      (* A recursive call that passes an argument on in its own position does
         not use it. Upstream's occurrence graph reaches the same fixpoint:
         the edge from the argument back to itself adds no occurrence. *)
      and recursive slots depth mask position = function
        | [] -> mask
        | (Var index as argument) :: rest ->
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
      let rec walk slots bound = function
        | Body body ->
            tick st;
            mark (mentions slots 0 0 body);
            patterns := min !patterns bound
        | Bind rest ->
            let mask =
              if bound < max_polarity_arguments then 1 lsl bound else 0
            in
            walk (mask :: slots) (bound + 1) rest
        | Bound (term, rest) ->
            walk (mentions slots 0 0 term :: slots) bound rest
        | Unreachable -> ()
        | Copattern _ ->
            (* The field functions take the same arguments. *)
            mark (-1);
            patterns := min !patterns bound
        | Split_literal { slot = position; cases; fallback } ->
            mark (slot slots (List.length slots - 1 - position));
            walk slots bound fallback;
            Iarray.iter (fun (_, subtree) -> walk slots bound subtree) cases
        | Split { slot = position; data; branches; _ } ->
            let mask = slot slots (List.length slots - 1 - position) in
            if not (eta_record st data) then mark mask;
            Iarray.iter
              (function
                | None -> ()
                | Some (count, subtree) ->
                    walk (List.init count (fun _ -> mask) @ slots) bound subtree)
              branches
      in
      walk [] 0 tree;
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
                    if bits land lnot mask <> 0 && free_in index term then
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
              | Pi (_, domain, body) ->
                  let bit = 1 lsl position in
                  let needed =
                    telescope (position + 1) ((bit land unused) :: slots) body
                  in
                  if needed land bit = 0 then needed
                  else needed lor dependencies slots domain
              | _ -> (
                  match spine_view [] type_ with
                  | Def id, arguments -> unfold position slots id arguments
                  | _ -> -1)
          and unfold position slots id arguments =
            let alias = global st id in
            match alias.definition with
            | Function { tree = Some tree; builtin = None; _ }
              when not alias.sealed -> (
                tick st;
                match alias_body 0 tree with
                | Some (count, body) ->
                    let count, body = alias_parameters count body in
                    if
                      count > max_polarity_arguments
                      || count <> List.length arguments
                    then -1
                    else (
                      charge st count;
                      enter st;
                      let parameters =
                        List.rev_map (dependencies slots) arguments
                      in
                      let needed =
                        telescope position parameters
                          (instantiate_solved st count body)
                      in
                      st.depth <- st.depth - 1;
                      needed)
                | None -> -1)
            | _ -> -1
          in
          let type_ = instantiate_solved st 0 (global st id).type_ in
          unused land lnot (telescope 0 [] type_)
  | _ -> 0

let nonvariant_slots = 64

(* A shared parameter is unused only if neither field observes it.
   Keep later arguments local to the selected field. Inspect one sibling
   directly so the two helpers never ask each other for a joint mask. *)
let field_nonvariant st id =
  let mask = compute_nonvariant ~aliases:true st id in
  let field = global st id in
  match (field.call_plan, field.definition) with
  | Pair_member member, Function { tree = Some tree; builtin = None; _ }
    when mask <> 0 && tree == member.source && not field.sealed -> (
      let owner = global st member.owner in
      match (owner.call_plan, owner.definition) with
      | Pair_call pair, Function { tree = Some source; builtin = None; _ }
        when source == pair.source && (not owner.sealed)
             && (id = pair.first || id = pair.second)
             && not (global st pair.record).sealed -> (
          let other = if id = pair.first then pair.second else pair.first in
          let shared = (1 lsl min max_polarity_arguments pair.arity) - 1 in
          match global st other with
          | {
           sealed = false;
           definition = Function { tree = Some body; builtin = None; _ };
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
  let cache = st.scope in
  match global st id with
  | {
   sealed = false;
   definition = Function { tree = Some tree; builtin = None; _ };
   _;
  }
    when can_reuse_opening st -> (
      let slot = id land (nonvariant_slots - 1) in
      match
        if Array.length cache.nonvariant = 0 then None
        else cache.nonvariant.(slot)
      with
      | Some (head, source, mask) when head = id && source == tree ->
          tick st;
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
  if is_undefined blocker && (global st (undefined_function blocker)).sealed
  then rigid
  else blocker

(* A frozen metavariable stands for a generalized variable, which upstream
   substitutes before retrying the equations that wait on it. Two calls
   stuck on it are then stuck on the same variable, so their arguments can
   be compared. Only that comparison treats it as fixed: agx may still meet
   the metavariable itself, and nothing else may fail on it. The same
   spine test applies to a missing clause both before and during
   inversion, when the opposite call waits for a metavariable. *)
let[@inline] fixed_for_spine st blocker =
  is_undefined blocker || blocker = rigid
  || (blocker >= 0 && st.metas.(blocker).frozen)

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
  | Literal of literal
  | Dot of term * bound list

and bound = Pattern of pattern | Let of term * bound list | Unused

type clause = {
  patterns : pattern list;
  variables : int;
  result : head;
  arity : int;
}

type pattern_cell =
  | Hole
  | Matched of int * pattern_cell ref list
  | Matched_literal of literal
  | Forced of term * slot list

and slot =
  | Argument of int * pattern_cell ref
  | Field of pattern_cell ref
  | Computed of term * slot list

exception Not_injective

(* Whether [term], under [slots], refers to [cell], directly or through a
   dot pattern or a constructor pattern. Index refinements are built from
   variables, constructors, literals, and applications; anything else
   counts as a reference. *)
let rec mentions_cell cell slots = function
  | Var index -> (
      match List.nth_opt slots index with
      | Some (Argument (_, other) | Field other) -> reaches cell other
      | Some (Computed (term, slots)) -> mentions_cell cell slots term
      | None -> false)
  | App (fn, argument) ->
      mentions_cell cell slots fn || mentions_cell cell slots argument
  | Con _ | Def _ | Lit _ -> false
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
              | Var other -> other = index
              | App (fn, argument) -> uses index fn || uses index argument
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
  | (Nat _ | Wide_nat _) as number when st.nat_zero >= 0 ->
      Head_constant (if natural_zero number then st.nat_zero else st.nat_suc)
  | _ -> Head_unknown

(* An eta record pattern exposes fields even for a neutral argument.
   Follow a single such split only for a saturated call whose body has
   a fixed datatype head. Field aliases do not consume arguments. *)
let eta_result_head st id tree arguments =
  (* Notation such as [pair = Σ] can introduce a plain alias. Only a
     fixed datatype head survives, never a variable or another split. *)
  let datatype_head term =
    match application_head term with
    | Def head when head <> erased -> (
        match (global st head).definition with
        | Datatype _ -> Head_constant head
        | _ -> Head_unknown)
    | _ -> Head_unknown
  in
  let rec walk split arity tree =
    tick st;
    match tree with
    | Bind rest -> walk split (arity + 1) rest
    | Split { slot; data; branches; index_refinements = None }
      when (not split) && slot < arity && eta_record st data
           && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (_, rest) -> walk true arity rest
        | None -> Head_unknown)
    | Bound (Var _, rest) when split -> walk true arity rest
    | Body term when split && List.compare_length_with arguments arity = 0 -> (
        match spine_view [] term with
        | Def head, args when head <> erased -> (
            match global st head with
            | { definition = Datatype _; _ } -> Head_constant head
            | {
             sealed = false;
             definition = Function { tree = Some alias; builtin = None; _ };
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
  if (global st id).sealed || rewriting_active st then Head_unknown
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
  tick st;
  match term with
  | App (fn, argument) -> body_head st slots fn (argument :: arguments)
  | Var index -> (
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
  | Con constructor -> Head_constant constructor
  | Lit literal -> literal_head st literal
  | Def id when id = erased -> Head_unknown
  | Def id -> (
      match (global st id).definition with
      | Datatype _ | Axiom -> Head_constant id
      | Function { tree = Some tree; builtin = None; _ } -> (
          match alias_body 0 tree with
          | Some (arity, body) when arity <= List.length arguments -> (
              let surplus = List.drop arity arguments in
              (* Charge forwarded arguments again on each unfolding. *)
              if surplus <> [] then charge st (List.length surplus);
              let rec strip arguments = function
                | App (fn, _) -> strip (arguments + 1) fn
                | head -> (head, arguments)
              in
              match strip 0 body with
              | Var index, extra when index < arity -> (
                  let argument = List.nth arguments (arity - 1 - index) in
                  (* In [apply tree x = tree x], the supplied constructor
                     survives application. An arbitrary function need not. *)
                  if extra = 0 && surplus = [] then
                    body_head st slots argument []
                  else
                    match application_head argument with
                    | Con constructor -> Head_constant constructor
                    | _ -> Head_unknown)
              (* A point-free alias may forward the remaining arguments
                 to another alias. Its bound variables are not clause slots. *)
              | _ -> body_head st [] body surplus)
          | None -> eta_result_head st id tree arguments
          | Some _ -> Head_unknown)
      | _ -> Head_unknown)
  | Pi _ -> Head_pi
  | Sort _ -> Head_sort
  | Lam _ | Meta _ | Proj _ -> Head_unknown

(* Numeric notation applies a projected method to a literal and its
   evidence. One public alias can stand for the projection. Only the
   computed result identifies a constructor: a user instance may map
   the literal to a completely different number. *)
let numeral_projection st id =
  let projection = function
    | Function
        {
          builtin = None;
          tree = Some (Bind (Bind (Bind (Body (Proj (Var 0, _, _))))));
          _;
        } ->
        true
    | _ -> false
  in
  match (global st id).definition with
  | Function { builtin = None; tree = Some (Body (Def target)); _ }
    when target <> erased ->
      projection (global st target).definition
  | definition -> projection definition

let clause_head st slots body =
  match (body_head st slots body [], body) with
  | ( Head_unknown,
      App
        ( App
            (App (App (App (Def converter, _), _), _), Lit (Nat _ | Wide_nat _)),
          _ ) )
    when converter <> erased && st.operand_capture = None
         && (not (rewriting_active st))
         && numeral_projection st converter -> (
      let env =
        List.mapi
          (fun index _ ->
            tick st;
            VRigid (index, []))
          slots
      in
      match force st (eval st env body) with
      | VLit lit -> literal_head st lit
      | _ -> Head_unknown)
  | head, _ -> head

(* Upstream [checkInjectivity]: the clauses by result head, or [None]. A
   function needs a clause with a proper match, that is on a datatype other
   than an eta record or on a literal, and at most one clause whose head is
   unknown. A clause under a split on a computed value, as with-abstraction
   makes, counts once with an unknown head. *)
let clause_inverse st id =
  match (global st id).definition with
  | Function { tree = Some tree; builtin = _; _ } -> (
      let clauses = ref [] and proper = ref false in
      let record arguments result =
        let patterns, variables = freeze_clause arguments in
        clauses :=
          { patterns; variables; result; arity = List.length arguments }
          :: !clauses
      in
      let rec walk slots arguments matching = function
        | Body body ->
            if matching then proper := true;
            record arguments (clause_head st slots body)
        | Bind rest ->
            let cell = ref Hole in
            walk
              (Argument (List.length arguments, cell) :: slots)
              (cell :: arguments) matching rest
        | Bound (term, rest) ->
            walk (Computed (term, slots) :: slots) arguments matching rest
        | Unreachable -> ()
        | Copattern _ ->
            (* Upstream gives copattern clauses no inverse head. *)
            record arguments Head_unknown
        | Split_literal { slot; cases; fallback } -> (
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
        | Split { slot; data; branches; index_refinements } -> (
            match List.nth_opt slots (List.length slots - 1 - slot) with
            | Some (Argument (_, cell) | Field cell) ->
                let constructors = (datatype_info st data).constructors in
                let matching = matching || not (eta_record st data) in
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
                                  tick st;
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
    | App (fn, Var i) when i = index && index < count ->
        tick st;
        principal count (index + 1) fn
    | Def head when index = count && head >= 0 -> (
        match (global st head).definition with
        | Datatype _ | Axiom -> true
        | _ -> false)
    | _ -> false
  in
  let rec independent count depth term =
    tick st;
    match term with
    | Var index -> index < depth - count || index >= depth
    | Def head -> head <> id
    | App (fn, arg) -> independent count depth fn && independent count depth arg
    | Proj (record, _, _) -> independent count depth record
    | Lam (_, body) -> independent count (depth + 1) body
    | Pi (_, domain, body) ->
        independent count depth domain && independent count (depth + 1) body
    | Sort (Universe l | Strict l | Proposition l) -> independent count depth l
    | Con _ | Meta _ | Lit _ | Sort _ -> true
  in
  let rec shallow count depth matched tree =
    tick st;
    match tree with
    | Bind rest -> shallow count (depth + 1) matched rest
    | Bound (value, rest) ->
        independent count depth value && shallow count (depth + 1) matched rest
    | Split { slot; branches; _ } when (not matched) && slot = count ->
        Iarray.for_all
          (function
            | None -> true
            | Some (fields, branch) ->
                shallow count (depth + fields) true branch)
          branches
    | Split_literal { slot; cases; fallback } when (not matched) && slot = count
      ->
        shallow count depth true fallback
        && Iarray.for_all
             (fun (_, branch) -> shallow count depth true branch)
             cases
    | Body term -> depth >= count && independent count depth term
    | Split _ | Split_literal _ | Copattern _ | Unreachable -> false
  in
  (* As in Agda, prefer the last eligible principal argument. *)
  let rec candidate tree count found = function
    | Pi (_, domain, body) ->
        tick st;
        let found =
          if count > 0 && principal count 0 domain && shallow count 0 false tree
          then Some count
          else found
        in
        candidate tree (count + 1) found body
    | _ -> found
  in
  match global st id with
  | { projection_status = Projection_at position; _ } -> Some position
  | {
   projection_status = Projection_candidate;
   sealed = false;
   definition = Function { tree = Some tree; _ };
   type_;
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
  let outer = st.solution_trail in
  let count = st.meta_count and solved = st.solved in
  let postponed = st.postponed and depth = st.depth and origin = st.origin in
  let rollback () =
    List.iter
      (fun (meta, previous) -> st.metas.(meta).solution <- previous)
      (Option.get st.solution_trail);
    if st.meta_count > count then
      Array.fill st.metas count (st.meta_count - count) (dummy_meta ());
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
  | exception Mismatch ->
      rollback ();
      Different
  | exception error ->
      rollback ();
      raise error

(* Projected paths compute only the requested field to allow a field to
   use its siblings. During whole-record conversion expose the constructor
   again, but only for fully applied definitions of records with eta. *)
let force_record st value =
  match force st value with
  | VBlocked (id, spine, blocker) as value
    when blocker = rigid && st.faces.path >= 0 -> (
      let rec expose tree = function
        | EApp _ :: rest -> (
            match tree with Bind tree -> expose tree rest | _ -> value)
        | [] -> (
            match tree with
            | Copattern { record; fields } when eta_record st record ->
                let info = datatype_info st record in
                let arguments = arguments_of spine in
                let values = ref [] in
                Iarray.iter
                  (fun field ->
                    tick st;
                    let v =
                      if field = erased then VDef (erased, [])
                      else apply_global st field arguments
                    in
                    values := v :: !values)
                  fields;
                VCon (info.constructors.(0), !values)
            | _ -> value)
        | EProj _ :: _ -> value
      in
      match (global st id).definition with
      | Function { tree = Some tree; _ } -> expose tree spine
      | _ -> value)
  | value -> value

(* Suspended prefixes end in rigid variables. Different prefix lengths
   leave a successor against a variable, and a literal cannot have that
   variable as its tail. Equal lengths still require comparing the tails
   at the caller's type, including their spines. *)
let cancel_offsets st left right =
  match (left, right) with
  | ( VDef (f, [ EApp (VRigid _ as x); EApp (VLit ((Nat _ | Wide_nat _) as a)) ]),
      VDef (g, [ EApp (VRigid _ as y); EApp (VLit ((Nat _ | Wide_nat _) as b)) ])
    )
    when f = g && left_addition st f ->
      if not (equal_literals a b) then raise Mismatch;
      #(x, y)
  | _ -> #(left, right)

let literal_predecessor st number argument =
  if natural_zero number then raise Mismatch;
  match argument with
  | VDef (id, [ EApp (VRigid _); EApp (VLit (Nat _ | Wide_nat _)) ])
    when left_addition st id ->
      raise Mismatch
  | _ -> VLit (natural_pred number)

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
        match Bytes.get slots variable with
        | '\002' -> VDef (names.one, [])
        | '\001' -> VDef (names.zero, [])
        | _ -> VRigid (variable, [])))
  else
    List.init level (fun index ->
        let variable = level - 1 - index in
        match List.assoc_opt variable map with
        | Some true -> VDef (names.one, [])
        | Some false -> VDef (names.zero, [])
        | None -> VRigid (variable, []))

(* A saturated path application or partial union can select its result
   before readback when the map directly fixes its deciding variable.
   In particular a right face alone cannot override a true left face. *)
let face_branch st names level map value =
  let endpoint id expected =
    id >= 0 && id < st.global_count
    && interval_endpoint st (VDef (id, [])) = Some expected
  in
  let select variable zero one =
    if variable < 0 || variable >= level then value
    else
      match List.assoc_opt variable map with
      | Some true when endpoint names.one Interval_one ->
          tick st;
          one
      | Some false when endpoint names.zero Interval_zero ->
          tick st;
          zero
      | _ -> value
  in
  match value with
  | VDef (id, spine) when id >= 0 && id < st.global_count -> (
      match (st.globals.(id).definition, spine) with
      | ( Primitive Path_apply,
          [
            EApp (VRigid (variable, []));
            EApp _;
            EApp right;
            EApp left;
            EApp _;
            EApp _;
          ] ) ->
          select variable left right
      | ( Primitive (Partial_union _),
          [
            EApp right;
            EApp left;
            EApp _;
            EApp _;
            EApp (VRigid (variable, []));
            EApp _;
          ] ) ->
          select variable right left
      | ( Primitive (Partial_union _),
          [
            EApp right;
            EApp left;
            EApp _;
            EApp _;
            EApp (VDef (neg, [ EApp (VRigid (variable, [])) ]));
            EApp _;
          ] )
        when neg >= 0 && neg < st.global_count
             &&
             match st.globals.(neg).definition with
             | Primitive (Interval_negation ep) -> ep = names
             | _ -> false ->
          select variable left right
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
    | VLam (_, c) -> List.compare_length_with c.env 48 <= 0
    | VDef (id, _) when nested && id >= 0 && id < st.global_count ->
        st.globals.(id).definition = Primitive (Partial_union names)
    | _ -> false
  in
  match map with
  | [ (variable, point) ]
    when variable >= 0 && variable < level && st.call_inference = Unique
         && st.operand_capture = None
         && (not (rewriting_active st))
         && eligible value -> (
      let exception Full in
      let start = st.fuel in
      let step () =
        if start - st.fuel >= 32_768 then raise Full;
        tick st
      in
      let endpoint = VDef ((if point then names.one else names.zero), []) in
      let seen = ref [||] in
      let rec visit depth v =
        if depth <= 0 then raise Full;
        step ();
        match v with
        | VRigid (k, []) ->
            if k <> variable then v else if nested then endpoint else raise Full
        | VRigid (k, _) when k = variable -> raise Full
        | VDef (_, []) | VFlex (_, []) | VLit _ | VLevel (_, []) -> v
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
        | VLam (b, c) ->
            let env = values depth c.env in
            if env == c.env then v else VLam (b, { c with env })
        | VPi (b, a, c) ->
            let dom = visit depth a in
            let env = values depth c.env in
            if dom == a && env == c.env then v else VPi (b, dom, { c with env })
        | VCon (i, xs) ->
            let ys = values depth xs in
            if ys == xs then v else VCon (i, ys)
        | VRigid (i, xs) ->
            let ys = spine depth xs in
            if ys == xs then v else VRigid (i, ys)
        | VFlex (i, xs) ->
            let ys = spine depth xs in
            if ys == xs then v else VFlex (i, ys)
        | VDef (i, xs) | VBlocked (i, xs, _) | VField_transport (i, xs) -> (
            let ys = spine depth xs in
            if ys == xs then v
            else if i < 0 || i >= st.global_count || st.globals.(i).sealed then
              raise Full
            else
              match (st.globals.(i).definition, v) with
              | (Axiom | Datatype _), VDef _ -> VDef (i, ys)
              | ( Primitive
                    ( Interval_negation _ | Interval_min | Interval_max
                    | Partial_union _ | Path_apply
                    | Kan (Transport, _) ),
                  _ ) ->
                  reapply st i ys
              | _ -> raise Full)
        | VSort (VUniverse a | VStrict a | VProposition a) ->
            if visit depth a == a then v else raise Full
        | VLevel (_, xs) ->
            List.iter (fun (a, _) -> if visit depth a != a then raise Full) xs;
            v
        | VSort _ | VLit _ -> v
        | VCall _ -> raise Full
      and values ?(direct = false) depth = function
        | [] -> []
        | x :: xs as all ->
            let y =
              match x with
              | VRigid (i, []) when direct && i = variable ->
                  step ();
                  endpoint
              | _ -> visit depth x
            in
            let ys = values ~direct (depth - 1) xs in
            if y == x && ys == xs then all else y :: ys
      and spine depth = function
        | [] -> []
        | e :: xs as all ->
            if depth <= 0 then raise Full;
            let r =
              match e with
              | EApp x ->
                  let y = visit depth x in
                  if x == y then e else EApp y
              | EProj _ ->
                  step ();
                  e
            in
            let ys = spine (depth - 1) xs in
            if r == e && ys == xs then all else r :: ys
      in
      let depth = min 256 (st.max_depth - st.depth) in
      try
        match value with
        | VLam (b, c) ->
            let env = values ~direct:true depth c.env in
            Some (if env == c.env then value else VLam (b, { c with env }))
        | _ -> Some (visit depth value)
      with Full -> None)
  | _ -> None

(* In a short conversion, constructing the scope proof can cost more
   than quoting the operand. Wait 8,192 further steps after the capture
   threshold and retain the ordinary path outside conversion scopes. *)
let expensive_face st =
  st.scope.opening_at >= 0 && st.fuel <= st.scope.capture_after - 8192

(* Share the full readback across sibling maps, still evaluating it
   separately in each environment. Between maps a successful solve
   increments [solved]. A failed trial restores both solutions and count.
   Neither quotation nor its guard escapes this comparison. *)
let compare_faces st names level maps left right (compare @ local) =
  let specialize () = st.operand_capture = None && not (rewriting_active st) in
  let multiple = match maps with _ :: _ :: _ -> true | _ -> false in
  let operand value =
    let saved = ref None in
    fun map env ->
      if map = [] then value
      else if not (specialize ()) then eval st env (quote st level value)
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
              if (not multiple) || branch != value then quote st level branch
              else
                match !saved with
                | Some (solved, body) when st.solved = solved -> body
                | _ ->
                    let body = quote_faces st level value in
                    saved := Some (st.solved, body);
                    body
            in
            eval st env body
  in
  let left = operand left and right = operand right in
  let proof = VDef (erased, []) in
  let rec each = function
    | [] -> ()
    | map :: rest ->
        let env = if map = [] then [] else face_environment names level map in
        compare map
          (apply st (left map env) proof)
          (apply st (right map env) proof);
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
let same_transport_line st level ~nested (l : closure) (r : closure) =
  let rec env l r =
    match (l, r) with
    | VRigid (x, []) :: xs, VRigid (y, []) :: ys when x = y ->
        tick st;
        env xs ys
    | [], [] -> true
    | _ -> false
  in
  let fuel = st.fuel in
  let buckets = 8192 and ways = 8 in
  let table = ref [||] in
  let rec term d a b =
    if a == b then true
    else
      match (a, b) with
      | Var a, Var b | Def a, Def b | Con a, Con b | Meta a, Meta b -> a = b
      | _ ->
          if d = 0 || fuel - st.fuel >= 8_388_608 then false
          else (
            tick st;
            let start = st.fuel in
            let large =
              fuel - start > 4096
              &&
              match a with App (App _, _) | Lam _ | Pi _ -> true | _ -> false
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
                | ( App (App (App (App (f, i), j), x), a),
                    App (App (App (App (g, k), l), y), b) ) ->
                    term (d - 1) f g
                    && term (d - 1) i k
                    && term (d - 1) j l
                    && term (d - 1) x y
                    && term (d - 1) a b
                | App (App (f, x), a), App (App (g, y), b) ->
                    term (d - 1) f g && term (d - 1) x y && term (d - 1) a b
                | App (f, a), App (g, b) -> term (d - 1) f g && term (d - 1) a b
                | Proj (a, i, p), Proj (b, j, q) ->
                    i = j && p = q && term (d - 1) a b
                | Lam (x, a), Lam (y, b) ->
                    binder (d - 1) x y && term (d - 1) a b
                | Pi (x, t, a), Pi (y, u, b) ->
                    binder (d - 1) x y && term (d - 1) t u && term (d - 1) a b
                | Sort (Universe a), Sort (Universe b)
                | Sort (Proposition a), Sort (Proposition b)
                | Sort (Strict a), Sort (Strict b) ->
                    term (d - 1) a b
                | Sort (Omega x), Sort (Omega y)
                | Sort (Proposition_omega x), Sort (Proposition_omega y)
                | Sort (Strict_omega x), Sort (Strict_omega y) ->
                    x = y
                | Sort Interval_universe, Sort Interval_universe
                | Sort Size_universe, Sort Size_universe
                | Sort Level_universe, Sort Level_universe ->
                    true
                | Lit a, Lit b -> equal_literals a b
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
    || a.visibility = b.visibility
       && a.irrelevant = b.irrelevant
       && a.erased = b.erased
       && (match (a.tactic, b.tactic) with
          | None, None -> true
          | Some a, Some b -> term d a b
          | _ -> false)
       &&
       match (a.transport_levels, b.transport_levels) with
       | Unknown_levels, Unknown_levels -> true
       | Closed_levels (a, b), Closed_levels (c, e) -> a = c && b = e
       | Open_levels (a, b), Open_levels (c, e) -> term d a c && term d b e
       | _ -> false
  in
  let depth = min 256 (st.max_depth - st.depth) in
  if env l.env r.env && term depth l.body r.body then true
  else if nested then
    let quote c =
      quote_line st (level + 1) (instantiate st c (VRigid (level, [])))
    in
    term depth (quote l) (quote r)
  else false

type lambda_read = {
  left_binder : binder;
  left_closure : closure;
  right_binder : binder;
  right_closure : closure;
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
      mutable after : int;
      mutable lambdas : lambda_read option array;
    }

let[@inline] inspect st @ local =
  if st.operand_capture = None && not (rewriting_active st) then exclave_
    Inspect { replay = false; after = st.fuel - 65_536; lambdas = [||] }
  else Read

let[@inline] can_solve (mode @ local) =
  match mode with
  | Read -> false
  | Solve -> true
  | Inspect probe ->
      probe.replay <- true;
      false

(* Identical lambda code can close over independently built copies of the
   same value graph. Establish reflexivity on that graph before opening the
   bodies. Never force a value, consult a solution or compare modulo erasure
   here. The table records only exact, completed pairs for this conversion.
   A different capture or a local limit leaves ordinary unification in charge. *)
let matching_captures st budget (left : closure) (right : closure) =
  let scope = st.scope in
  let start = st.fuel in
  let step () =
    if start - st.fuel >= budget then false
    else (
      tick st;
      true)
  in
  let rec same depth a b =
    a == b
    || depth > 0 && step ()
       &&
       match (a, b) with
       | VRigid (i, []), VRigid (j, []) | VDef (i, []), VDef (j, []) -> i = j
       | VLit i, VLit j -> i == j
       | _ when start - st.fuel < 96 && Array.length scope.captures = 0 ->
           node (depth - 1) a b
       | _ ->
           if Array.length scope.captures = 0 then
             scope.captures <- Array.make 2048 [];
           let slot = Hashtbl.hash_param 128 128 a land 2047 in
           let seen = scope.captures.(slot) in
           List.exists (fun (x, y) -> a == x && b == y) seen
           ||
           let before = st.fuel in
           let equal = node (depth - 1) a b in
           (if equal && before - st.fuel >= 8 then
              let pairs = scope.captures.(slot) in
              if List.length pairs < 16 then
                scope.captures.(slot) <- (a, b) :: pairs);
           equal
  and node depth a b =
    match (a, b) with
    | VRigid (i, s), VRigid (j, t)
    | VDef (i, s), VDef (j, t)
    | VField_transport (i, s), VField_transport (j, t)
    | VFlex (i, s), VFlex (j, t) ->
        i = j && spine depth s t
    | VCall (i, s, x), VCall (j, t, y) ->
        i = j && spine depth s t && same depth x y
    | VBlocked (i, s, k), VBlocked (j, t, l) ->
        k = l && i = j && spine depth s t
    | VCon (i, xs), VCon (j, ys) -> i = j && values depth xs ys
    | VLam (p, c), VLam (q, d) -> p == q && closure depth c d
    | VPi (p, x, c), VPi (q, y, d) ->
        p == q && same depth x y && closure depth c d
    | VSort (VUniverse x), VSort (VUniverse y) -> same depth x y
    | VLevel (i, xs), VLevel (j, ys) -> i = j && levels depth xs ys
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
    | x :: xs, y :: ys -> step () && same depth x y && values depth xs ys
    | _ -> false
  and spine depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | EApp x :: xs, EApp y :: ys ->
        step () && same depth x y && spine depth xs ys
    | EProj (i, j) :: xs, EProj (k, l) :: ys ->
        i = k && j = l && step () && spine depth xs ys
    | _ -> false
  and closure depth (c : closure) d =
    c.body == d.body && values depth c.env d.env
  in
  closure (min 256 (st.max_depth - st.depth)) left right

let same_captures st left right =
  let equal = matching_captures st 65_536 left right in
  if not equal then st.scope.capture_after <- st.fuel - 256;
  equal

(* A completed lambda inspection is evidence for this ordered pair only.
   Require the same code and exact captured graphs at this binder level.
   A shallower caller has at least the depth available on the first visit.
   The enclosing inspection keeps any replay request, including one from a
   child of a failed comparison. No entry crosses into a solving walk. *)
let lambda_buckets = 32
let lambda_ways = 4

let lambda_slot (left : closure) =
  let bucket = Hashtbl.hash_param 16 48 left land (lambda_buckets - 1) in
  bucket * lambda_ways

let seen_lambda st table level a (l : closure) b (r : closure) =
  let slot = lambda_slot l in
  let rec find i =
    if i = lambda_ways then false
    else
      match table.(slot + i) with
      | None -> false
      | Some p ->
          p.level_at = level && st.depth <= p.depth_at && a == p.left_binder
          && b == p.right_binder
          && l.body == p.left_closure.body
          && r.body == p.right_closure.body
          && (l == p.left_closure || matching_captures st 512 l p.left_closure)
          && (r == p.right_closure || matching_captures st 512 r p.right_closure)
          || find (i + 1)
  in
  find 0

let save_lambda st table level a l b r =
  let slot = lambda_slot l in
  Array.blit table slot table (slot + 1) (lambda_ways - 1);
  table.(slot) <-
    Some
      {
        left_binder = a;
        left_closure = l;
        right_binder = b;
        right_closure = r;
        level_at = level;
        depth_at = st.depth;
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
    | Atom of (value * bool)
    | Product of formula * formula
    | Sum of formula * formula

  type pending =
    | Done
    | Left of value * bool * bool * pending
    | Right of formula * bool * pending

  let clauses st root =
    let rec visit term rest rev length choices acc =
      tick st;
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
          charge st length;
          resume choices (List.rev rev :: acc)
    and resume choices acc =
      match choices with
      | [] -> List.rev acc
      | (t, rest, rev, length) :: choices -> visit t rest rev length choices acc
    in
    visit root [] [] 0 [] []

  let form st value =
    let rec read value positive pending =
      tick st;
      let value = force st value in
      match interval_view st value with
      | Interval_endpoint endpoint ->
          finish
            (if endpoint = Interval_one = positive then One else Zero)
            pending
      | Interval_complement inner -> read inner (not positive) pending
      | Interval_meet (left, right) ->
          read right positive (Left (left, positive, positive, pending))
      | Interval_join (left, right) ->
          read right positive (Left (left, positive, not positive, pending))
      | Interval_atom -> (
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
              charge st 2;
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
        | VRigid (i, []) -> (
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
      tick st;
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
          tick st;
          min 65536 (count + List.length c))
        0 right
    in
    let size = min width (max 0 level) in
    let dense = Array.make (2 * size) missing in
    let sparse = ref (Face_slots.of_list []) in
    let slot create = function
      | VRigid (i, []), p -> (
          tick st;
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
                tick st;
                x.seen = stamp)))
        pivots
    in
    let rec all stamp = function
      | [] -> true
      | clause :: rest ->
          tick st;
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
  match global st id with
  | {
   absurd_lambda = true;
   sealed = false;
   definition = Function { tree = Some _; builtin = None; constant = None };
   _;
  } ->
      true
  | _ -> false

let rec same st level left right =
  let depth = st.depth in
  try
    unify st Read level left right;
    true
  with Mismatch ->
    st.depth <- depth;
    false

and postpone st (mode @ local) level left right =
  if can_solve mode then
    st.postponed <-
      {
        level;
        left;
        right;
        origin = st.origin;
        inversion = st.inversion_depth;
        arguments = st.argument_depth;
        guarded = false;
      }
      :: st.postponed
  else raise Mismatch

(* Congruence is sufficient even if transporting the function would
   expand a large dependent type. Never solve its inputs by inversion.
   When the read fails, ordinary forcing exposes the pointwise rule. *)
and same_field_transport st level left right =
  match (left, right) with
  | VField_transport (i, xs), VField_transport (j, ys)
    when i = j && st.operand_capture = None && not (rewriting_active st) ->
      tick st;
      enter st;
      let equal = same_spine st level xs ys in
      st.depth <- st.depth - 1;
      equal
  | _ -> false

and unify st (mode @ local) level left right =
  if
    left != right
    && (not (same_field_transport st level left right))
    && not
         (st.call_inference <> Unique
         && mode = Solve
         && lossy_compare st level left right)
  then (
    tick st;
    enter st;
    (match (force_record st left, force_record st right) with
    (* Structural equality of the raw captures survives a solution change.
       Keep evaluated openings and completed reads tied to their solutions. *)
    | VLam (a, l), VLam (b, r)
      when a == b && l.body == r.body
           && st.fuel <= st.scope.capture_after
           && st.scope.opening_at >= 0 && st.operand_capture = None
           && (not (rewriting_active st))
           && same_captures st l r ->
        ()
    | VLam (a, l), VLam (b, r) -> (
        match mode with
        | Inspect p when st.fuel <= p.after && can_reuse_opening st ->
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
              if before - st.fuel >= 4096 then (
                if Array.length p.lambdas = 0 then
                  p.lambdas <- Array.make (lambda_buckets * lambda_ways) None;
                save_lambda st p.lambdas level a l b r))
        | _ -> unify_lambdas st mode level a l b r)
    | VLam _, VDef (id, spine) when partial_element st id spine ->
        unify_on_faces st mode level id spine left
    | VDef (id, spine), VLam _ when partial_element st id spine ->
        unify_on_faces st mode level id spine right
    (* Extending the context for function eta would put a fresh argument
       after the interval. Solve the line while the point is still newest.
       Assignment checks both faces and rolls back a blocked candidate. *)
    | VBlocked (id, blocked, _), (VLam (binder, _) as rhs)
    | (VLam (binder, _) as rhs), VBlocked (id, blocked, _)
      when binder.visibility = Explicit
           && (not (binder.irrelevant || binder.erased))
           && st.faces.path >= 0 && path_application st id && can_solve mode
           && st.operand_capture = None
           && (not (rewriting_active st))
           && (match blocked with
              | [ EApp (VRigid (i, [])); EApp path; _; _; EApp family; _ ]
                when i = level - 1 -> (
                  match force st path with
                  | VFlex _ -> (
                      match force st (apply st family (VRigid (i, []))) with
                      | VPi (b, _, _) ->
                          b.visibility = Explicit
                          && not (b.irrelevant || b.erased)
                      | _ -> false)
                  | _ -> false)
              | _ -> false)
           && assign_path st level blocked rhs ->
        ()
    | VLam (binder, closure), other ->
        (* Eta must supply the same erased argument as an explicit call
           to the neutral function would receive. *)
        let fresh =
          if binder.irrelevant then VDef (erased, []) else VRigid (level, [])
        in
        unify st mode (level + 1)
          (instantiate st closure fresh)
          (apply st other fresh)
    | other, VLam (binder, closure) ->
        let fresh =
          if binder.irrelevant then VDef (erased, []) else VRigid (level, [])
        in
        unify st mode (level + 1) (apply st other fresh)
          (instantiate st closure fresh)
    | ( VPi (left_binder, left_domain, left),
        VPi (right_binder, right_domain, right) ) ->
        if
          left_binder.visibility <> right_binder.visibility
          || left_binder.irrelevant <> right_binder.irrelevant
          || left_binder.erased <> right_binder.erased
        then raise Mismatch;
        unify st mode level left_domain right_domain;
        let fresh = VRigid (level, []) in
        let pending = st.postponed in
        unify st mode (level + 1)
          (instantiate st left fresh)
          (instantiate st right fresh);
        if
          st.postponed != pending && left.body == right.body
          && left_binder.visibility = Explicit
          && (not (left_binder.irrelevant || left_binder.erased))
          && st.faces.path >= 0 && st.operand_capture = None
          && (not (rewriting_active st))
          && can_solve mode
        then recover_function_line st level pending left.env right.env
    | VSort left, VSort right -> unify_sort st mode level left right
    | (VLevel _ as left), right | left, (VLevel _ as right) ->
        unify_level st mode level left right
    | VLit left, VLit right ->
        if not (equal_literals left right) then raise Mismatch
    | VLit ((Nat _ | Wide_nat _) as number), VCon (constructor, [ argument ])
      when constructor = st.nat_suc ->
        unify st mode level (literal_predecessor st number argument) argument
    | VCon (constructor, [ argument ]), VLit ((Nat _ | Wide_nat _) as number)
      when constructor = st.nat_suc ->
        unify st mode level argument (literal_predecessor st number argument)
    | VLit ((Nat _ | Wide_nat _) as number), VCon (constructor, [])
    | VCon (constructor, []), VLit ((Nat _ | Wide_nat _) as number)
      when constructor = st.nat_zero ->
        if not (natural_zero number) then raise Mismatch
    | VCon (s, [ x ]), VCon (t, [ y ]) when s = st.nat_suc && t = s ->
        let #(x, y) = cancel_offsets st x y in
        unify st mode level x y
    | VCon (left, left_fields), VCon (right, right_fields) ->
        if left <> right then raise Mismatch;
        unify_values st mode level left_fields right_fields
    | VRigid (left, left_spine), VRigid (right, right_spine) ->
        if left <> right then raise Mismatch;
        unify_spine st mode level left_spine right_spine
    | VFlex (left_meta, left_spine), VFlex (right_meta, right_spine) ->
        if left_meta = right_meta then (
          if meta_frozen st left_meta then
            unify_spine st mode level left_spine right_spine
          else if not (same_spine st level left_spine right_spine) then
            postpone st mode level left right)
        else if not (can_solve mode) then raise Mismatch
        else if
          (* Either side may be the one whose scope contains the other; a
             metavariable that is kept is tried last, and of two that are
             kept the older. *)
          not
            (if
               st.metas.(left_meta).kept
               && ((not st.metas.(right_meta).kept) || right_meta > left_meta)
             then
               assign st level right_meta right_spine (force st left)
               || assign st level left_meta left_spine (force st right)
             else
               assign st level left_meta left_spine (force st right)
               || assign st level right_meta right_spine (force st left))
        then (
          (* [?F Γ (f Γ z) = ?A Γ]. A clause call permanently stuck on z
             cannot lose it. Prune the offending argument before later
             instantiations replace z with matchable constructors. *)
          let restrict meta spine prefix other =
            match spine with
            | EApp arg :: rest
              when (not st.metas.(meta).kept) && not st.metas.(meta).frozen -> (
                match force st arg with
                | VBlocked (fn, EApp (VRigid (z, [])) :: args, blocker)
                  when blocker = rigid && clause_neutral st fn
                       && (not (rewriting_active st))
                       && z < max_polarity_arguments && full_context z rest
                       && nonvariant_arguments st fn land (1 lsl z) = 0
                       && same_spine st level rest args
                       && same_spine st level rest prefix ->
                    prune_neutral_arguments st level meta spine other
                | _ -> ())
            | _ -> ()
          in
          restrict left_meta left_spine right_spine right;
          restrict right_meta right_spine left_spine left;
          postpone st Solve level left right)
    (* A frozen generalized variable is rigid. Compare a record with
       it field by field, as for an ordinary variable, without solving
       the parameter or assigning through a projection. *)
    | (VFlex (meta, _) as parameter), VCon (constructor, fields)
      when can_solve mode && st.metas.(meta).frozen && st.metas.(meta).kept
           && eta_record st (constructor_info st constructor).datatype ->
        unify_eta st mode level constructor fields parameter false
    | VCon (constructor, fields), (VFlex (meta, _) as parameter)
      when can_solve mode && st.metas.(meta).frozen && st.metas.(meta).kept
           && eta_record st (constructor_info st constructor).datatype ->
        unify_eta st mode level constructor fields parameter true
    | VFlex (meta, spine), other ->
        if not (can_solve mode) then raise Mismatch;
        solve st level meta spine other left right
    | other, VFlex (meta, spine) ->
        if not (can_solve mode) then raise Mismatch;
        solve st level meta spine other left right
    | left, right
      when interval_expression st left || interval_expression st right ->
        unify_interval st mode level left right
    (* Solve a whole path before record eta splits its fields.
       Point constructors also determine lines, including constant
       edges of a cube. The trial must discharge both endpoints. *)
    | VBlocked (id, blocked, _), (VCon _ as rhs)
    | (VCon _ as rhs), VBlocked (id, blocked, _)
      when st.faces.path >= 0 && path_application st id && can_solve mode
           && assign_path st level blocked rhs ->
        ()
    | VCon (constructor, fields), other
      when eta_record st (constructor_info st constructor).datatype ->
        unify_eta st mode level constructor fields other true
    | other, VCon (constructor, fields)
      when eta_record st (constructor_info st constructor).datatype ->
        unify_eta st mode level constructor fields other false
    (* A path can be the constant line at a call stuck on a variable.
       Keep both endpoint checks inside the ordinary assignment trial. *)
    | VBlocked (id, blocked, _), VBlocked (_, _, blocker)
      when st.faces.path >= 0 && path_application st id && can_solve mode
           && blocker = rigid
           && assign_path st level blocked right ->
        ()
    | VBlocked (_, _, blocker), VBlocked (id, blocked, _)
      when st.faces.path >= 0 && path_application st id && can_solve mode
           && blocker = rigid
           && assign_path st level blocked left ->
        ()
    (* Agda's [bothAbsurd]. Function comparison already compares the
       domains and applies the two helpers to a fresh variable. Only
       calls stuck on checked absurd clauses can ignore their spines. *)
    | VBlocked (a, _, x), VBlocked (b, _, y)
      when x = rigid && y = rigid && checked_absurd st a && checked_absurd st b
      ->
        ()
    | ( VBlocked (left_id, left_spine, left_blocker),
        VBlocked (right_id, right_spine, right_blocker) )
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
              (st.faces.hcomp >= 0 && left_blocker = rigid
             && right_blocker = rigid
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
        else if not (same_spine st level left_spine right_spine) then
          postpone st mode level left right
    | VBlocked (id, blocked, _), ((VDef _ | VRigid _ | VPi _) as rhs)
    | ((VDef _ | VRigid _ | VPi _) as rhs), VBlocked (id, blocked, _)
      when path_application st id && can_solve mode
           && assign_path st level blocked rhs ->
        ()
    | VBlocked (id, spine, blocker), other when settled st blocker <> rigid ->
        if
          not
            (can_solve mode
            && (invert_successor_sum st level id spine other
               || use_injectivity st level id spine blocker other))
        then postpone st mode level left right
    | other, VBlocked (id, spine, blocker) when settled st blocker <> rigid ->
        if
          not
            (can_solve mode
            && (invert_successor_sum st level id spine other
               || use_injectivity st level id spine blocker other))
        then postpone st mode level left right
    | ( VBlocked (fn, EApp arg :: prefix, blocker),
        VDef (comp, (EApp base :: _ as result)) )
    | ( VDef (comp, (EApp base :: _ as result)),
        VBlocked (fn, EApp arg :: prefix, blocker) )
      when blocker = rigid && st.faces.path >= 0
           && (match (global st comp).definition with
              | Primitive (Kan (Homogeneous_composition, _)) -> true
              | _ -> false)
           && st.operand_capture = None
           && not (rewriting_active st) ->
        let transport =
          match base with
          | VDef (id, _) -> id
          | VCon _ when st.faces.transport >= 0 -> st.faces.transport
          | _ -> raise Mismatch
        in
        compare_split_comp st mode level fn prefix arg comp transport result
    | VDef (id, spine), ((VRigid _ | VDef _) as other)
      when st.faces.path >= 0 && glue_eta st mode level id spine other ->
        ()
    | ((VRigid _ | VDef _) as other), VDef (id, spine)
      when st.faces.path >= 0 && glue_eta st mode level id spine other ->
        ()
    | VDef (left, left_spine), VDef (right, right_spine) ->
        if left <> right then
          if path_application st left || path_application st right then
            unify_path st mode level left left_spine right right_spine
          else
            unify_partial_functions st mode level left left_spine right
              right_spine
        else if partial_element st left left_spine then
          unify_on_faces st mode level left left_spine
            (VDef (right, right_spine))
        else if left <> erased && awaits_argument st left then
          if compare_partial_spine st mode level left_spine right_spine then ()
          else
            (* Upstream compares terms of a function type by eta, so a
               partial application unfolds once both sides are applied; its
               arguments are not compared one by one. *)
            let fresh = VRigid (level, []) in
            unify st mode (level + 1)
              (apply st (VDef (left, left_spine)) fresh)
              (apply st (VDef (right, right_spine)) fresh)
        else if left <> erased then
          match (global st left).definition with
          | Primitive (Kan (Transport, _))
            when st.faces.path >= 0 && st.operand_capture = None
                 && not (rewriting_active st) ->
              unify_transport st mode level 0 left_spine right_spine
          | Primitive Path_apply -> (
              (* Eta can represent [p @ i @ j] as [(p @ i) j]. Expose the
                 shorter spine's outer path application to align the two. *)
              match List.compare_lengths left_spine right_spine with
              | 0 -> unify_spine st mode level left_spine right_spine
              | n when n < 0 ->
                  unify st mode level
                    (path_unfold st left_spine)
                    (VDef (right, right_spine))
              | _ ->
                  unify st mode level
                    (VDef (left, left_spine))
                    (path_unfold st right_spine))
          | Primitive (Kan (Homogeneous_composition, names))
            when st.operand_capture = None && not (rewriting_active st) ->
              unify_composition st mode level names.endpoints left_spine
                right_spine
          | Primitive (Kan ((Glue _ | Unglue _), _))
            when (match mode with Solve -> true | _ -> false)
                 && trial ~commit:true st (fun () ->
                        unify_spine st Solve level left_spine right_spine)
                    = Fits ->
              ()
          | Primitive (Kan (Glue _, names)) -> (
              (* The first six arguments are exactly the Glue type. Only
                 the section lives on its face. Check the image everywhere. *)
              match (left_spine, right_spine) with
              | ( EApp image
                  :: EApp side
                  :: (EApp _ :: EApp _ :: EApp face :: [ _; _; _ ] as prefix),
                  EApp other :: EApp side' :: ([ _; _; _; _; _; _ ] as prefix')
                ) ->
                  unify_glue st mode level names.endpoints prefix prefix';
                  let flexible value =
                    match force st value with VFlex _ -> true | _ -> false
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
          | Primitive (Kan (Unglue _, names)) -> (
              match (left_spine, right_spine) with
              | ( EApp x :: ([ _; _; _; _; _; _ ] as prefix),
                  EApp y :: ([ _; _; _; _; _; _ ] as prefix') ) ->
                  unify_glue st mode level names.endpoints prefix prefix';
                  unify st mode level x y
              | _ -> unify_spine st mode level left_spine right_spine)
          | Primitive (Kan (Glue_type _, names)) ->
              unify_glue st mode level names.endpoints left_spine right_spine
          | _ -> unify_spine st mode level left_spine right_spine
        else reuse_erased_evidence st mode level left_spine right_spine
    | VDef (id, spine), (VCon _ as constructor)
    | (VCon _ as constructor), VDef (id, spine)
      when st.faces.path >= 0 && awaits_argument st id ->
        unify_constructor_path st mode level id spine constructor
    | VDef (id, _), (VRigid _ | VBlocked _)
    | (VRigid _ | VBlocked _), VDef (id, _)
      when awaits_argument st id -> (
        (* A checked function stays a [VDef] only while it lacks arguments,
           so both sides are functions: compare them by eta. *)
        let fresh = VRigid (level, []) in
        (* When a definition applies an unknown path to the reversed
           coordinate, keep both endpoints of the opposing neutral path.
           An ordinary application would lose them when the solution
           is checked at the two faces. *)
        let at_neutral fn args neutral applied =
          match force st applied with
          | VBlocked (op, EApp point :: _, _)
            when op = st.faces.path_elim && can_solve mode
                 &&
                 match interval_view st (force st point) with
                 | Interval_complement _ -> true
                 | _ -> false -> (
              match applied_type st (global st fn) args with
              | VDef (p, [ EApp y; EApp x; EApp family; EApp l ])
                when p = st.faces.path ->
                  apply_global st op [ l; family; x; y; neutral; fresh ]
              | _ -> apply st neutral fresh)
          | _ -> apply st neutral fresh
        in
        match (left, right) with
        | VDef (fn, args), VRigid _ ->
            let body = apply st left fresh in
            unify st mode (level + 1) body (at_neutral fn args right body)
        | VRigid _, VDef (fn, args) ->
            let body = apply st right fresh in
            unify st mode (level + 1) (at_neutral fn args left body) body
        | _ ->
            unify st mode (level + 1) (apply st left fresh)
              (apply st right fresh))
    | VDef (id, spine), _ when partial_element st id spine ->
        unify_on_faces st mode level id spine right
    | _, VDef (id, spine) when partial_element st id spine ->
        unify_on_faces st mode level id spine left
    | VDef (id, spine), other when path_application st id ->
        unify st mode level (path_unfold st spine) other
    | other, VDef (id, spine) when path_application st id ->
        unify st mode level other (path_unfold st spine)
    | _ -> raise Mismatch);
    st.depth <- st.depth - 1)

(* Compare the unreduced application before ordinary conversion. Any
   delay or disagreement, including in the final read-only check of the
   images, restores all assignments before falling back. *)
and lossy_compare st level left right =
  tick st;
  enter st;
  let expose = function
    | VFlex (meta, spine) as v -> (
        match st.metas.(meta).solution with
        | None -> v
        | Some solution -> apply_spine st solution spine)
    | v -> v
  in
  let result =
    match (expose left, expose right) with
    | VCall (id, xs, a), VCall (other, ys, b)
      when id = other
           && infer_arguments st.call_inference id
           && not (may_be_projection_like st id) ->
        trial ~commit:true st (fun () ->
            let before = st.postponed and solved = st.solved in
            unify_stuck_spines st Solve level id xs ys;
            (* Pruning an argument can solve its head but leave that same
               equation pending. Retry that single direct argument once
               before checking the image. Any remaining delay still
               rolls the trial back, including the pruning. *)
            (match st.postponed with
            | q :: tail
              when st.call_inference = Lossy && tail == before
                   && st.solved > solved && (not q.guarded) && q.level = level
                   && q.inversion = st.inversion_depth
                   && q.arguments = st.argument_depth + 1
                   &&
                   match (q.left, q.right) with
                   | VFlex (m, _), _ | _, VFlex (m, _) -> meta_solved st m
                   | _ -> false ->
                st.postponed <- before;
                unify_argument st Solve level q.left q.right
            | _ -> ());
            (* This check cannot solve. Keep completed lambda reads local to
               the trial, including any mode-dependent comparison. *)
            unify st (inspect st) level a b [@nontail])
        = Fits
    | VFlex (m, sp), (VCall _ as v) | (VCall _ as v), VFlex (m, sp) ->
        assign st level m sp v
    | _ -> false
  in
  st.depth <- st.depth - 1;
  result

and unify_lambdas st (mode @ local) level a left b right =
  let fresh =
    if a.irrelevant && b.irrelevant then VDef (erased, [])
    else VRigid (level, [])
  in
  unify st mode (level + 1)
    (instantiate st left fresh)
    (instantiate st right fresh)

(* Preserve the order of [unify_spine], including its projection checks.
   The family is the only operand whose comparison may be discharged
   syntactically. Its level, face and base still use the current mode. *)
and unify_transport st (mode @ local) level projections left right =
  match (left, right) with
  | EProj (i, _) :: ls, EProj (j, _) :: rs when i = j ->
      unify_transport st mode level (projections + 1) ls rs
  | ( [ EApp base; EApp face; EApp (VLam (x, l) as family); EApp u ],
      [ EApp base'; EApp face'; EApp (VLam (y, r) as family'); EApp u' ] ) ->
      unify st mode level u u';
      if
        not
          (family == family'
          || (not (x.irrelevant || y.irrelevant))
             && x.erased = y.erased
             && x.visibility = y.visibility
             && st.depth < st.max_depth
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
      match (global st id).definition with
      | Primitive (Partial_union _) -> true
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
    match (global st id).definition with
    | Primitive (Partial_union names) -> names
    | _ -> raise (Internal "partial element")
  in
  let system = VDef (id, spine) in
  match arguments_of spine with
  | [ _; left_face; right_face; _; _; _ ] -> (
      match (face_maps st left_face, face_maps st right_face) with
      | Some left_maps, Some right_maps ->
          compare_faces st names level (left_maps @ right_maps) other system
            (fun _ left right -> unify st mode level left right)
          [@nontail]
      | _ -> postpone st mode level system other)
  | _ -> raise (Internal "partial element")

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
        eval st env (quote st level value)
      in
      if
        st.operand_capture <> None || rewriting_active st
        || not (expensive_face st)
      then read value
      else
        let branch = face_branch st names level map value in
        match restrict_face_operand st ~nested:false names level map branch with
        | Some restricted -> restricted
        | None -> read branch)

(* Agda maps a split on a higher inductive type over composition.
   Require the last argument to be the scrutinee, with no refinement
   of indices, and the motive to be constant in that argument. *)
and split_target st entry prefix source base =
  let arity = List.length prefix in
  let rec split n = function
    | Bind rest when n > 0 ->
        tick st;
        split (n - 1) rest
    | Bind (Split { slot; data; branches; index_refinements = None })
      when n = 0 && data = source && slot = arity ->
        branches
    | _ -> raise Mismatch
  in
  (match (entry.definition, (global st source).definition) with
  | ( Function { tree = Some tree; _ },
      Datatype { defined = true; record = false; indices = 0; constructors; _ }
    )
    when not (entry.sealed || (global st source).sealed) ->
      let branches = split arity tree in
      if not (has_path_branch st constructors branches 0) then raise Mismatch
  | _ -> raise Mismatch);
  match applied_type st entry prefix with
  | VPi (_, VDef (data, _), body)
    when data = source && not (free_in 0 body.body) ->
      force st (instantiate st body base)
  | _ -> raise Mismatch

and map_sides st map sides =
  let open Build in
  let builder = create () in
  let f = capture builder map in
  let u = capture builder sides in
  let term =
    lambda "i"
      (fun i -> lambda ~irrelevant:true "o" (fun o -> f <@> (u <@> i <@> o)))
      0
  in
  eval st (environment builder) term

(* Compare the two images only after fixing the same function
   parameters, source carrier and extent. The target need not be
   a closed type when the same map is used on both sides. *)
and same_split_images st (mode @ local) level fn left right =
  match (left, right) with
  | EApp arg :: prefix, EApp arg' :: args -> (
      match (force st arg, force st arg') with
      | ( VDef (op, [ EApp base; EApp sides; EApp face; EApp ty; EApp l ]),
          VDef
            (op', [ EApp other; EApp walls; EApp extent; EApp carrier; EApp u ])
        )
        when op = op' && st.faces.hcomp = op && st.operand_capture = None
             && not (rewriting_active st) -> (
          match (global st op).definition with
          | Primitive (Kan (Homogeneous_composition, names)) -> (
              let compare () =
                let source =
                  match force st ty with
                  | VDef (source, _) -> source
                  | _ -> raise Mismatch
                in
                ignore (split_target st (global st fn) prefix source base);
                unify_spine st mode level prefix args;
                unify st mode level l u;
                unify st mode level ty carrier;
                unify st mode level face extent;
                let map = VDef (fn, prefix) in
                unify_composition_system st mode level names.endpoints face
                  (map_sides st map sides) (map_sides st map walls)
                  (apply st map base) (apply st map other)
              in
              match trial ~commit:true st compare with
              | Fits -> true
              | Different -> false
              | Waits ->
                  postpone st mode level
                    (VBlocked (fn, left, rigid))
                    (VBlocked (fn, right, rigid));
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
  let entry = global st fn in
  let names =
    match ((global st comp).definition, (global st transport).definition) with
    | ( Primitive (Kan (Homogeneous_composition, names)),
        Primitive (Kan (Transport, other)) )
      when names = other ->
        names
    | _ -> raise Mismatch
  in
  let source, face, sides, base =
    match force st arg with
    | VDef (op, [ EApp base; EApp sides; EApp face; EApp (VDef (source, _)); _ ])
      when op = comp ->
        (source, face, sides, base)
    | _ -> raise Mismatch
  in
  let target = split_target st entry prefix source base in
  let universe =
    match target with
    | VDef (id, args)
      when (not (global st id).sealed)
           && (eta_record st id
              ||
              match (global st id).definition with
              | Datatype { defined = true; indices = 0; record = false; _ } ->
                  true
              | _ -> false) -> (
        match applied_type st (global st id) args with
        | VSort (VUniverse u) -> u
        | _ -> raise Mismatch)
    | _ -> raise Mismatch
  in
  let constant v = VLam (explicit "i", { env = [ v ]; body = Var 1 }) in
  let map = VDef (fn, prefix) in
  let mapped = map_sides st map sides in
  match
    heterogeneous_composition st ~transport ~composition:comp names
      (constant universe) (constant target) face mapped (apply st map base) []
  with
  | VDef (id, rhs) when id = comp -> (
      match (result, rhs) with
      | ( EApp base :: EApp sides :: (EApp face :: [ _; _ ] as prefix),
          EApp other :: EApp sides' :: (EApp _ :: [ _; _ ] as prefix') ) ->
          unify_spine st mode level prefix prefix';
          unify_composition_system st mode level names.endpoints face sides
            sides' base other
      | _ -> raise Mismatch)
  | _ -> raise Mismatch

(* A composition system supplies a partial element at every interval
   point. Compare its images on the common face after checking the
   carrier, extent and base. The mapped element rule produces closed
   datatype targets. A path composition also needs both endpoint
   faces. Keep ordinary spine comparison elsewhere. Opening
   nested systems over parameterized carriers can duplicate the entire
   surrounding environment at every face. *)
and unify_composition st (mode @ local) level names left right =
  match (left, right) with
  | ( EApp base
      :: EApp sides
      :: (EApp face :: [ EApp (VDef (id, [])); _ ] as prefix),
      EApp other
      :: EApp sides'
      :: (EApp _ :: [ EApp (VDef (id', [])); _ ] as prefix') )
    when id = id'
         &&
         match (global st id).definition with
         | Datatype info ->
             info.defined && (not info.record) && info.parameters = 0
             && info.indices = 0
         | _ -> false ->
      unify_spine st mode level prefix prefix';
      unify_composition_system st mode level names face sides sides' base other
  | ( EApp base
      :: EApp sides
      :: (EApp face :: [ EApp (VDef (id, _)); _ ] as prefix),
      EApp other
      :: EApp sides'
      :: (EApp _ :: [ EApp (VDef (id', _)); _ ] as prefix') )
    when id = st.faces.path && id' = id ->
      unify_spine st mode level prefix prefix';
      unify_composition_system st mode level names face sides sides' base other
  | _ -> unify_spine st mode level left right

and unify_composition_system st (mode @ local) level names face sides sides'
    base other =
  let flexible value =
    match force st value with VFlex _ -> true | _ -> false
  in
  (match
     if flexible sides || flexible sides' then None else face_maps st face
   with
  | None -> unify st mode level sides sides'
  | Some maps ->
      let at u = apply st u (VRigid (level, [])) in
      compare_faces st names (level + 1) maps (at sides) (at sides')
        (fun _ a b -> unify st mode (level + 1) a b));
  unify st mode level base other

(* The carrier and face of Glue are ordinary arguments. The side type
   and equivalence are both partial elements over that same face. In
   particular a projection of a system can compute on each face even
   when the system itself is stuck at a generic point. *)
and unify_glue st (mode @ local) level names left right =
  match (left, right) with
  | ( EApp equiv :: EApp side :: (EApp face :: [ _; _; _ ] as prefix),
      EApp equiv' :: EApp side' :: (EApp _ :: [ _; _; _ ] as prefix') ) -> (
      unify_spine st mode level prefix prefix';
      (* A missing partial argument can be inferred as a whole. Applying
         it to an erased proof first would lose that pattern solution.
         Four lambdas are already rigid here. Keep inspecting their
         images in the original mode so a nested effect still requests
         replay, even on the last face. *)
      let flexible value =
        match force st value with VFlex _ -> true | _ -> false
      in
      let whole =
        match (side, side', equiv, equiv') with
        | VLam _, VLam _, VLam _, VLam _ -> false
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
                  apply st
                    (substitute_faces st names level map value)
                    (VDef (erased, []))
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
  | EApp image
    :: EApp side
    :: (EApp _ :: EApp _ :: EApp face :: [ _; _; _ ] as prefix) -> (
      match (global st id).definition with
      | Primitive (Kan (Glue _, names)) -> (
          match force st image with
          | VDef (head, EApp element :: arguments)
            when (match (global st head).definition with
                 | Primitive (Kan (Unglue { glue; _ }, _)) -> glue = id
                 | _ -> false)
                 && same_spine st level prefix arguments
                 && same st level element other -> (
              match face_maps st face with
              | None -> false
              | Some maps ->
                  List.for_all
                    (fun map ->
                      let at = substitute_faces st names.endpoints level map in
                      same st level
                        (apply st (at side) (VDef (erased, [])))
                        (at element))
                    maps)
          | VDef (composition, _) -> (
              match other with
              | VDef (transport, [ EApp base; EApp psi; EApp family; EApp _ ])
                when (global st transport).definition
                     = Primitive (Kan (Transport, names))
                     && (global st composition).definition
                        = Primitive (Kan (Homogeneous_composition, names)) -> (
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
                      postpone st mode level (VDef (id, spine)) other;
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
  let endpoints = names.endpoints in
  let zero = VDef (endpoints.zero, []) and one = VDef (endpoints.one, []) in
  let fresh = VRigid (level, []) in
  let proof = VDef (erased, []) in
  let check left right = unify st Read level left right in
  let kit, la, lt, a, phi, t, e =
    match force st (apply st family fresh) with
    | VDef (head, [ EApp e; EApp t; EApp phi; EApp a; EApp lt; EApp la ]) -> (
        match (global st head).definition with
        | Primitive (Kan (Glue_type kit, _)) -> (kit, la, lt, a, phi, t, e)
        | _ -> raise Mismatch)
    | _ -> raise Mismatch
  in
  (match uniform_face st names level phi with
  | None -> raise Mismatch
  | Some extent -> check extent psi);
  let at point value =
    substitute_faces st endpoints (level + 1) [ (level, point) ] value
  in
  check (at false phi) one;
  let boundary =
    apply_global st endpoints.max
      [ psi; apply_global st names.negation [ psi ] ]
  in
  check (at true phi) boundary;
  let target = List.map (fun v -> EApp (at true v)) [ e; t; phi; a; lt; la ] in
  unify_glue st Read level endpoints prefix target;
  let hcomp value =
    match force st value with
    | VDef (id, [ EApp x; EApp u; EApp face; EApp carrier; EApp l ])
      when id = composition ->
        unify st mode level l (at true la);
        check carrier (at true a);
        check face boundary;
        (u, x)
    | _ -> raise Mismatch
  in
  let outer, inner = hcomp image in
  let system, start = hcomp inner in
  let env = List.init level (fun i -> VRigid (level - i - 1, [])) in
  let forward r value =
    let line body =
      let family =
        VLam (explicit "j", { env; body = quote st (level + 1) body })
      in
      VLam
        ( explicit "j",
          {
            env = [ family; r ];
            body = App (Var 1, App (App (Def endpoints.max, Var 0), Var 2));
          } )
    in
    apply_global st transport [ line la; line a; r; value ]
  in
  let initial =
    glue_image st kit.equiv_fun (at false la) (at false lt) (at false a)
      (at false t) (at false e) base
  in
  check start (forward zero initial);
  let maps =
    match face_maps st boundary with
    | Some maps -> maps
    | None -> raise Mismatch
  in
  List.iter
    (fun map ->
      let restrict = substitute_faces st endpoints (level + 1) map in
      let partial u = apply st (restrict u) proof in
      let wall u = apply st (apply st (restrict u) fresh) proof in
      let compare left right = unify st Read (level + 1) left right in
      let result = restrict inner in
      match interval_endpoint st (force st (restrict psi)) with
      | Some Interval_one ->
          let current =
            glue_image st kit.equiv_fun (restrict la) (restrict lt) (restrict a)
              (restrict t) (restrict e) (restrict base)
          in
          compare (wall system) (restrict (forward fresh current));
          compare (partial side) (restrict base);
          compare (wall outer) result
      | Some Interval_zero ->
          compare (wall system) (restrict start);
          let final = partial (at true e) in
          let contract = project st (project st final 1 kit.snd) 0 kit.proof in
          let centre = project st (apply st contract result) 0 kit.fst in
          compare (partial side) (project st centre 0 kit.fst);
          compare (wall outer) (apply st (project st centre 1 kit.snd) fresh)
      | _ -> raise Mismatch)
    maps

and path_application st id =
  match (global st id).definition with
  | Primitive Path_apply -> true
  | _ -> false

(* A copattern call at a generic point is stuck on the record. If
   assignment quotes just that call, the resulting lambda will apply the
   definition as an ordinary function even at its two endpoints. Restore
   the eliminator from the declared path type before abstracting the
   point. Use the call's own faces, never those of the proposed solution. *)
and projected_line st x rhs =
  let rec projected = function
    | Bind t -> projected t
    | Copattern { record; _ } -> not (eta_record st record)
    | _ -> false
  in
  match rhs with
  | VBlocked (fn, EApp (VRigid (k, []) as i) :: prefix, reason)
    when k = x && reason = rigid && fn >= 0 && st.faces.path_elim >= 0
         && st.operand_capture = None
         && not (rewriting_active st) -> (
      let entry = global st fn in
      match entry.definition with
      | Function { tree = Some t; _ } when projected t -> (
          match applied_type st entry prefix with
          | VDef (p, ([ _; _; _; _ ] as boundary)) when p = st.faces.path ->
              VDef
                ( st.faces.path_elim,
                  EApp i :: EApp (VDef (fn, prefix)) :: boundary )
          | _ -> rhs
          | exception Mismatch -> rhs)
      | _ -> rhs)
  | _ -> rhs

(* Solve [?p @ i @ j … = v] by abstracting the right side over
   consecutive fresh interval variables. Keep each path eliminator so
   both faces of each dimension compute after assignment. *)
and assign_path st level blocked rhs =
  let names = st.faces.endpoints in
  let check (path, left, right) =
    let solution = force st path in
    unify st Solve level (apply st solution (VDef (names.zero, []))) left;
    unify st Solve level (apply st solution (VDef (names.one, []))) right
  in
  let rec collect next points faces = function
    | [ EApp i; EApp path; EApp right; EApp left; _; _ ] -> (
        tick st;
        match force st i with
        (* Negation is its own inverse. Reflect the last coordinate
           of the candidate, check both endpoints and replay the
           original equation read-only before committing. *)
        | VDef (neg, [ EApp inner ]) as reversed
          when points = [] && faces = [] && st.operand_capture = None
               && (not (rewriting_active st))
               &&
               match (global st neg).definition with
               | Primitive (Interval_negation ep) ->
                   ep.zero = names.zero && ep.one = names.one
               | _ -> false -> (
            match (force st inner, force st path) with
            | (VRigid (x, []) as point), VFlex (meta, args)
              when x = next
                   && List.for_all
                        (function
                          | EApp v -> (
                              match force st v with
                              | VRigid (k, []) -> k < x
                              | _ -> false)
                          | _ -> false)
                        args ->
                trial ~commit:true st (fun () ->
                    let env =
                      List.init level (fun i ->
                          tick st;
                          if i = 0 then reversed else VRigid (level - 1 - i, []))
                    in
                    let candidate = eval st env (quote st level rhs) in
                    if not (assign st level meta (EApp point :: args) candidate)
                    then raise Mismatch;
                    check (path, left, right);
                    unify st Read level (apply st (force st path) reversed) rhs)
                = Fits
            | _ -> false)
        (* When a square solution is checked on its inner faces the
           outer coordinate is no longer the newest variable. A point
           constructor may still determine that edge. Comparing families
           under a binder also exposes [?p i = q i] or [?p i = x], with
           q or x (possibly a projection) in scope before i. Keep both
           faces. Assignment checks that no later variable escapes. *)
        | VRigid (x, []) as point
          when x = next
               || x < next && points = []
                  &&
                  match rhs with
                  | VCon _ -> true
                  | VRigid (k, ([] | [ EProj _ ])) -> k < x
                  | (VDef (op, spine) | VRigid (_, EApp (VDef (op, spine)) :: _))
                    when op = st.faces.path_elim ->
                      (* A map applied to a path point, as in the fiber
                         family [λ i → Σ A (λ a → f a ≡ g (q i))].
                         The full candidate still passes scope checking,
                         both endpoint checks and a read-only replay. *)
                      let rec at_point spine =
                        tick st;
                        match spine with
                        | [
                         EApp (VRigid (j, [])); EApp (VRigid (k, _)); _; _; _; _;
                        ] ->
                            j = x && k < x
                        | EApp (VRigid (k, ([] | [ EProj _ ]))) :: rest
                          when k < x ->
                            at_point rest
                        | EProj _ :: rest -> at_point rest
                        | _ -> false
                      in
                      (match rhs with VRigid (k, _) -> k < x | _ -> true)
                      && at_point spine
                  | _ -> false -> (
            let points = EApp point :: points in
            let faces = (path, left, right) :: faces in
            match force st path with
            | VBlocked (id, args, _) when path_application st id ->
                collect (x - 1) points faces args
            | VFlex (meta, args)
              when List.for_all
                     (function
                       | EApp v -> (
                           match force st v with
                           | VRigid (k, []) -> k < x
                           | _ -> false)
                       | _ -> false)
                     args ->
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
                    then raise Mismatch;
                    List.iter check faces;
                    if
                      candidate != rhs
                      || x < next
                         &&
                         match rhs with
                         | VRigid (_, EApp _ :: _) -> true
                         | _ -> false
                    then
                      unify st Read level (apply st (force st path) point) rhs)
                = Fits
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  names.zero >= 0 && names.one >= 0
  &&
  match (blocked, rhs) with
  | ( EApp (VRigid (a, []) as arg)
      :: ([ EApp (VRigid (i, []) as point); EApp path; _; _; _; _ ] as line),
      VDef
        ( op,
          EApp (VRigid (b, []))
          :: ([ EApp (VRigid (j, [])); _; _; _; _; _ ] as other) ) )
    when op = st.faces.path_elim && a = b
         && a = level - 1
         && i = j
         && i = level - 2 ->
      (* Strip the common fresh argument from two function-valued lines.
         Solve the path with both faces intact and replay the full equation
         without making any further assignments. *)
      trial ~commit:true st (fun () ->
          if not (assign_path st level line (VDef (op, other))) then
            raise Mismatch;
          unify st Read level
            (apply st (apply st (force st path) point) arg)
            rhs)
      = Fits
  | ( [ EApp (VRigid (i, []) as point); EApp path; EApp right; EApp left; _; _ ],
      VDef
        ( op,
          [ EApp (VRigid (j, [])); EApp (VBlocked (_, _, blocker)); _; _; _; _ ]
        ) )
    when op = st.faces.path_elim && i = j && i = level - 2 && blocker = rigid
    -> (
      (* Extensionality can introduce the domain variable after the
         interval variable: [?p Γ x @ i = q x @ i]. Abstract the two
         variables in application order. The intact path eliminator
         computes both endpoints when checking the candidate. *)
      match force st path with
      | VFlex (meta, (EApp (VRigid (x, [])) :: rest as args))
        when x = level - 1
             && List.for_all
                  (function EApp (VRigid (k, [])) -> k < i | _ -> false)
                  rest ->
          trial ~commit:true st (fun () ->
              if not (assign st level meta (EApp point :: args) rhs) then
                raise Mismatch;
              check (path, left, right);
              unify st Read level (apply st (force st path) point) rhs)
          = Fits
      | _ -> false)
  | _ -> collect (level - 1) [] [] blocked

(* Comparing two copies of the same Pi body can expose [(?p @ i) x]
   only after evaluating [(q @ i) x] to a stuck helper. Recover [q]
   from the other closure only if the new equations actually compare
   these lines at the fresh argument. The captured type, including both
   faces, must agree. Leave all constraints for the ordinary retry. *)
and recover_function_line st level pending left right =
  let recover flex named =
    match (force st flex, force st named) with
    | ( VBlocked
          (elim, (EApp (VRigid (i, [])) :: EApp path :: boundary as line), _),
        VDef (fn, EApp (VRigid (j, [])) :: prefix) )
      when elim = st.faces.path_elim && i = j
           && i = level - 1
           && List.compare_length_with boundary 4 = 0
           && fn >= 0 && awaits_argument st fn -> (
        let observes a b =
          match (a, b) with
          | ( VBlocked (id, EApp (VRigid (x, [])) :: args, _),
              VBlocked
                (_, EApp (VRigid (y, [])) :: EApp (VRigid (k, [])) :: _, reason)
            ) ->
              id = elim && args == line && x = level && y = level && k = i
              && reason = rigid
          | _ -> false
        in
        let rec find = function
          | (eq : postponed) :: rest as all when all != pending ->
              tick st;
              if
                (not eq.guarded)
                && eq.level = level + 1
                && (observes eq.left eq.right || observes eq.right eq.left)
              then Some eq
              else find rest
          | _ -> None
        in
        match (force st path, find st.postponed) with
        | VFlex (meta, args), Some eq
          when List.for_all
                 (fun arg ->
                   tick st;
                   match arg with EApp (VRigid (k, [])) -> k < i | _ -> false)
                 args ->
            ignore
              (trial ~commit:true st (fun () ->
                   let declared = applied_type st (global st fn) prefix in
                   unify st Read level declared (VDef (st.faces.path, boundary));
                   if not (assign st level meta args (VDef (fn, prefix))) then
                     raise Mismatch;
                   unify st Read eq.level eq.left eq.right))
        | _ -> ())
    | _ -> ()
  in
  match (left, right) with
  | [ (VBlocked _ as flex) ], [ (VDef _ as named) ]
  | [ (VDef _ as named) ], [ (VBlocked _ as flex) ] ->
      recover flex named
  | _ -> ()

(* A neutral path application against something else. Eta for paths
   applies the other side to a fresh variable as a function, so compare
   [p @ r] there as the application [p r]. [r] is not an endpoint, or the
   path application would have reduced. *)
and path_unfold st spine =
  match List.rev spine with
  | EApp _ :: EApp _ :: EApp _ :: EApp _ :: EApp path :: EApp point :: rest ->
      List.fold_left (apply_elim st) (apply st path point) rest
  | _ -> raise Mismatch

and unify_path st (mode @ local) level left left_spine right right_spine =
  if path_application st left then
    unify st mode level (path_unfold st left_spine) (VDef (right, right_spine))
  else
    unify st mode level (VDef (left, left_spine)) (path_unfold st right_spine)

and awaits_argument st id =
  match (global st id).definition with
  | Function { tree = Some _; _ } -> true
  | _ -> false

and applied_type st entry spine =
  let consume type_ = function
    | EApp argument -> (
        tick st;
        match force st type_ with
        | VPi (_, _, closure) -> instantiate st closure argument
        | VDef (id, [ _; _; EApp family; _ ]) when id = st.faces.path ->
            apply st family argument
        | _ -> raise Mismatch)
    | EProj _ -> raise Mismatch
  in
  force st (List.fold_left consume entry.type_value (List.rev spine))

(* A named path such as [cong f p] may reduce at a generic point to
   a path constructor. Keep its boundary wrapper: applying a bare
   constructor would append a field instead of opening the path. *)
and unify_constructor_path st (mode @ local) level id spine constructor =
  match applied_type st (global st id) spine with
  | VDef (path, boundary) when path = st.faces.path -> (
      let fresh = VRigid (level, []) in
      match force st (apply st (VDef (id, spine)) fresh) with
      | VDef (head, EApp (VRigid (i, [])) :: EApp (VCon _ as actual) :: faces)
        when path_application st head && i = level
             && List.compare_length_with faces 4 = 0 ->
          unify_spine st mode (level + 1) boundary faces;
          unify st mode (level + 1) actual constructor
      | VBlocked (_, _, blocker) when blocker >= 0 ->
          (* Retry the original path, preserving the constructor boundary
             while an overloaded argument waits for its carrier. *)
          postpone st mode level (VDef (id, spine)) constructor
      | _ -> raise Mismatch)
  | _ -> raise Mismatch

(* Compare checked functions at a Pi type by applying them to a fresh
   argument. The applications can determine universes left open by the
   telescope equations. Distinct datatype heads remain nominal. *)
and unify_partial_functions st (mode @ local) level left left_spine right
    right_spine =
  let left_entry = global st left and right_entry = global st right in
  (match (left_entry.definition, right_entry.definition) with
  | Primitive (Kan (Transport, _)), Function { tree = Some _; _ }
    when path_transport st left left_spine ->
      ()
  | Function { tree = Some _; _ }, Primitive (Kan (Transport, _))
    when path_transport st right right_spine ->
      ()
  | Primitive (Kan (Homogeneous_composition, _)), Function { tree = Some _; _ }
    when path_composition st left left_spine ->
      ()
  | Function { tree = Some _; _ }, Primitive (Kan (Homogeneous_composition, _))
    when path_composition st right right_spine ->
      ()
  | Function { tree = Some _; _ }, Function { tree = Some _; _ }
  | Function { tree = Some _; _ }, Datatype { defined = true; _ }
  | Datatype { defined = true; _ }, Function { tree = Some _; _ } ->
      ()
  | _ -> raise Mismatch);
  match
    ( applied_type st left_entry left_spine,
      applied_type st right_entry right_spine )
  with
  | VDef (id, l), VDef (other, r) when id = st.faces.path && other = id ->
      (* Both checked definitions still await an interval pattern. The
         fresh variable is neutral, so path application runs their clauses. *)
      unify_spine st mode level l r;
      let fresh = VRigid (level, []) in
      unify st mode (level + 1)
        (apply st (VDef (left, left_spine)) fresh)
        (apply st (VDef (right, right_spine)) fresh)
  | ( VPi (left_binder, left_domain, left_codomain),
      VPi (right_binder, right_domain, right_codomain) )
    when left_binder.visibility = right_binder.visibility
         && not (left_binder.irrelevant || right_binder.irrelevant) ->
      unify st mode level left_domain right_domain;
      let fresh = VRigid (level, []) in
      let inner = level + 1 in
      unify st mode inner
        (instantiate st left_codomain fresh)
        (instantiate st right_codomain fresh);
      unify st mode inner
        (apply st (VDef (left, left_spine)) fresh)
        (apply st (VDef (right, right_spine)) fresh)
  | _ -> raise Mismatch

(* The erased applications agree regardless of their witnesses. During
   elaboration, a checked witness can solve an underscore whose scope admits
   it. A failed assignment adds no equation. Bare proof tokens have no
   witnesses, so they cannot require the enclosing inspection to replay. *)
and reuse_erased_evidence st (mode @ local) level left right =
  let rec evidence value =
    match force st value with
    | VDef (id, [ EApp inner ]) when id = erased ->
        tick st;
        evidence inner
    | other -> other
  in
  match (left, right) with
  | [ EApp left ], [ EApp right ] when can_solve mode ->
      let left = evidence left and right = evidence right in
      let reuse proof = function
        | VFlex (meta, spine) when st.metas.(meta).irrelevant_goal -> (
            match proof with
            | VDef (id, _) when id = erased -> false
            | _ -> (
                (* As upstream's [compareIrrelevant], a failed assignment,
                   such as [_m := _m] once the witnesses agree, falls back
                   without an error. *)
                let depth = st.depth in
                try assign st level meta spine proof
                with Mismatch ->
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
  (not (rewrite_uninvertible st id))
  &&
  match (result, spine) with
  | VRigid (variable, []), [ EApp right; EApp unknown ] -> (
      (* [_ + m ≟ m] for a variable [m]: only zero returns [m] unchanged,
         as a successor would return a constructor. Upstream solves this
         by inverting the clauses of addition; it leaves a sum with any
         other fixed addend open. *)
      match ((global st id).definition, force st right, force st unknown) with
      | ( Function { builtin = Some Nat_plus; _ },
          VRigid (addend, []),
          (VFlex _ as unknown) )
        when addend = variable ->
          unify st Solve level unknown (VLit (Nat 0));
          true
      | _ -> false)
  | VCon (constructor, [ predecessor ]), [ EApp right; EApp unknown ]
    when constructor = st.nat_suc -> (
      match (global st id).definition with
      | Function { builtin = Some Nat_plus; _ } -> (
          let right = force st right in
          let rigid_right =
            match right with
            | VRigid _ -> true
            | VBlocked (_, _, blocker) -> blocker = rigid
            | _ -> false
          in
          match force st unknown with
          | VFlex _ when rigid_right -> (
              let rec peel count result =
                tick st;
                match force st result with
                | VCon (constructor, [ predecessor ])
                  when constructor = st.nat_suc ->
                    peel (count + 1) predecessor
                | value when same st level value right ->
                    Some (count, VLit (Nat 0))
                | VBlocked (head, [ EApp second; EApp first ], blocker)
                  when head = id && blocker = rigid
                       && same st level second right ->
                    Some (count, first)
                | _ -> None
              in
              match peel 1 predecessor with
              | None -> false
              | Some (count, tail) ->
                  let rec successors count tail =
                    if count = 0 then tail
                    else (
                      tick st;
                      successors (count - 1)
                        (apply st (VCon (st.nat_suc, [])) tail))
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
  match force st value with
  | VCall _ | VField_transport _ -> assert false
  | VBlocked (id, _, blocker) when settled st blocker = rigid ->
      Some (Head_constant id)
  | VDef (id, _) when id <> erased -> Some (Head_constant id)
  | VCon (constructor, _) -> Some (Head_constant constructor)
  | VLit literal -> (
      match literal_head st literal with
      | Head_unknown -> None
      | head -> Some head)
  | VRigid (variable, _) -> Some (Head_rigid variable)
  | VPi _ -> Some Head_pi
  | VSort _ -> Some Head_sort
  | VDef _ | VBlocked _ | VFlex _ | VLam _ | VLevel _ -> None

(* Upstream [useInjectivity] for [f us = v] with [f us] blocked on a
   metavariable and [v] not. Returns whether the equation was handled. *)
and use_injectivity st level id spine blocker other =
  (* Agda makes a function with rewrite rules not injective. *)
  if rewrite_uninvertible st id then false
  else
    match clause_inverse st id with
    | None -> false
    (* Upstream's [InversionDepthReached]: inverting an unsatisfiable
       equation such as [double ?x = suc (double ?y)] produces another one
       forever. Past the limit the equation waits, and a metavariable it
       would have solved is reported unsolved. *)
    | Some _
      when st.inversion_depth >= st.max_inversion_depth
           || st.argument_depth >= st.max_inversion_depth ->
        false
    | Some clauses -> (
        let rec arguments found = function
          | [] -> Some found
          | EApp argument :: rest -> arguments (argument :: found) rest
          | EProj _ :: _ -> None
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
                  match (global st id).definition with
                  | Axiom | Datatype _ -> true
                  | Constructor { datatype; fields; _ } ->
                      fields = 0 || not (datatype_info st datatype).record
                  | Function _ | Primitive _ -> false)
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
                  match (global st id).definition with
                  | Constructor { datatype; _ } -> eta_record st datatype
                  | _ -> false)
              | _ -> false
            in
            (* An eta record cannot be the ordinary constructor opposite
               this call. Require exact saturation and visible, fixed
               constructor results before trying the unique clause. *)
            let disjoint_result clauses =
              let visible (_, clause) =
                tick st;
                clause.arity = count
                &&
                match clause.result with
                | Head_constant c -> (
                    match global st c with
                    | {
                     sealed = false;
                     definition = Constructor { datatype; _ };
                     _;
                    } ->
                        (not (global st datatype).sealed)
                        && (datatype_info st datatype).defined
                    | _ -> false)
                | _ -> false
              in
              match force st other with
              | VCon (ctor, fields)
                when st.operand_capture = None
                     && (not (rewriting_active st))
                     && (not (global st id).sealed)
                     && not (global st ctor).sealed ->
                  let info = constructor_info st ctor in
                  (not (global st info.datatype).sealed)
                  && (not (datatype_info st info.datatype).record)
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
                match force st other with
                | VBlocked (other_id, other_spine, _)
                | VDef (other_id, other_spine)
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
                      tick st;
                      if supplied = arity then (
                        unify st Solve level left right;
                        true)
                      else
                        match force st type_ with
                        | VPi (binder, _, closure)
                          when not (binder.irrelevant || binder.erased) ->
                            let fresh = VRigid (level, []) in
                            expand (level + 1) (supplied + 1)
                              (instantiate st closure fresh)
                              (apply st left fresh) (apply st right fresh)
                        | _ -> false
                    in
                    match applied_type st (global st id) spine with
                    | type_ -> expand level count type_ (VDef (id, spine)) other
                    | exception Mismatch -> false)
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
                  match force st other with
                  | VBlocked (other_id, other_spine, blocker)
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
                          | [] -> raise Mismatch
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
      else go (variable + 1) (EApp (VRigid (variable, [])) :: spine)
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
            let value = VFlex (fresh_meta st, scope) in
            variables.(number) <- Some value;
            value)
    | Literal literal -> VLit literal
    | Constructor (constructor, patterns) ->
        VCon (constructor, List.rev_map (build scope) patterns)
    | Dot (term, bounds) -> eval st (List.map (bound scope) bounds) term
  and bound scope = function
    | Pattern pattern -> build scope pattern
    | Let (term, bounds) -> eval st (List.map (bound scope) bounds) term
    | Unused -> VLit (Nat 0)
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
          match force st argument with
          | VFlex (_, scope) -> scope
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
        match force st type_ with
        | VPi (_, domain, closure) ->
            check position argument domain;
            along (position + 1) (instantiate st closure argument) check rest
        | _ -> type_)
  in
  let rec typed_constructor _ value type_ =
    match (force st value, force st type_) with
    | VCon (constructor, fields), (VDef (data, spine) as expected)
      when (constructor_info st constructor).datatype = data -> (
        let rec take count = function
          | EApp argument :: rest when count > 0 ->
              argument :: take (count - 1) rest
          | _ -> []
        in
        let parameters =
          take (datatype_info st data).parameters (List.rev spine)
        in
        let applied =
          along 0 (global st constructor).type_value
            (fun _ _ _ -> ())
            parameters
        in
        let result = along 0 applied typed_constructor (List.rev fields) in
        let depth = st.depth in
        try unify st Solve level result expected
        with Mismatch -> st.depth <- depth)
    | _ -> ()
  in
  let typed_constructors () =
    ignore
      (along 0 (global st id).type_value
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
      (fun (meta, previous) -> st.metas.(meta).solution <- previous)
      (Option.get st.solution_trail);
    if st.meta_count > count then
      Array.fill st.metas count (st.meta_count - count) (dummy_meta ());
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
    force st (VBlocked (id, spine, blocker))
  with
  | VBlocked (again, _, _) when again = id ->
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
  let info = datatype_info st (constructor_info st constructor).datatype in
  let count = List.length fields in
  let rec each index = function
    | [] -> ()
    | field :: rest ->
        (* An irrelevant field is the same whatever it holds. *)
        (if not (irrelevant_field info index) then
           let projected = project st other index info.projections.(index) in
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
  if interval_blocked st left || interval_blocked st right then (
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
        raise Mismatch
      else postpone st mode level left right

and same_interval_term st level left right =
  tick st;
  equal_terms (quote st level left) (quote st level right)

and interval_blocked st value =
  match force st value with
  | VFlex _ -> true
  | VBlocked (_, _, blocker) -> blocker <> rigid
  | _ -> false

and interval_expression st value =
  match interval_view st value with Interval_atom -> false | _ -> true

and interval_canonical form =
  List.for_all
    (List.for_all (fun (atom, _) ->
         match atom with VRigid (_, []) -> true | _ -> false))
    form

(* [left ≤ right]: every conjunction on the left is below some conjunction on
   the right, that is, contains all of its literals. *)
and interval_below st level left right =
  if
    Rigid_clauses.large left && Rigid_clauses.large right
    && st.operand_capture = None
    && not (rewriting_active st)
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
                  tick st;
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
  let depth = st.depth in
  try
    unify_spine st mode level left right;
    true
  with Mismatch ->
    st.depth <- depth;
    false

and unify_values st (mode @ local) level left right =
  match (left, right) with
  | [], [] -> ()
  | left :: left_rest, right :: right_rest ->
      unify_values st mode level left_rest right_rest;
      unify st mode level left right
  | _ -> raise Mismatch

(* [compareElims] starts a new problem for each compared argument.
   Siblings share the parent depth. Nested inversion has its own limit. *)
and unify_argument st (mode @ local) level left right =
  let depth = st.argument_depth in
  st.argument_depth <- depth + 1;
  match unify st mode level left right with
  | () -> st.argument_depth <- depth
  | exception error ->
      st.argument_depth <- depth;
      raise error

and unify_spine st (mode @ local) level left right =
  match (left, right) with
  | [], [] -> ()
  | EApp left :: left_rest, EApp right :: right_rest ->
      unify_spine st mode level left_rest right_rest;
      unify_argument st mode level left right
  | EProj (left, _) :: left_rest, EProj (right, _) :: right_rest ->
      if left <> right then raise Mismatch;
      unify_spine st mode level left_rest right_rest
  | _ -> raise Mismatch

(* Compare two stuck applications of the same function argument by
   argument, skipping the arguments it never uses. Upstream [compareElims]
   ignores such a [Nonvariant] argument, so [f n ?m = f n k] leaves [?m]
   open when no clause of [f] uses its second argument. An erased argument can
   still supply checked evidence for an irrelevant goal on the other side. *)
and unify_stuck_spines st (mode @ local) level id left right =
  if left != right then
    let nonvariant = nonvariant_arguments st id in
    if nonvariant = 0 then unify_spine st mode level left right
    else
      let rec go left right =
        match (left, right) with
        | [], [] -> 0
        | EApp left :: left_rest, EApp right :: right_rest ->
            let position = go left_rest right_rest in
            (if
               position >= max_polarity_arguments
               || nonvariant land (1 lsl position) = 0
             then unify_argument st mode level left right
             else
               match (left, right) with
               | VDef (left, left_spine), VDef (right, right_spine)
                 when left = erased && right = erased ->
                   reuse_erased_evidence st mode level left_spine right_spine
               | _ -> ());
            position + 1
        | EProj (left, _) :: left_rest, EProj (right, _) :: right_rest ->
            if left <> right then raise Mismatch;
            go left_rest right_rest + 1
        | _ -> raise Mismatch
      in
      ignore (go left right)

and unify_sort st (mode @ local) level left right =
  match (left, right) with
  | VUniverse left, VUniverse right | VProposition left, VProposition right ->
      unify st mode level left right
  | VOmega left, VOmega right
  | VStrict_omega left, VStrict_omega right
  | VProposition_omega left, VProposition_omega right ->
      if left <> right then raise Mismatch
  | VStrict left, VStrict right -> unify st mode level left right
  | VInterval_universe, VInterval_universe
  | VLevel_universe, VLevel_universe
  | VSize_universe, VSize_universe ->
      ()
  | _ -> raise Mismatch

(* Atoms are deduplicated only syntactically, so two atoms of one side can be
   convertible ([f x] and [f tt] by record eta). Equal counts with a one-sided
   inclusion would then let [f x ⊔ f tt] equal [f tt ⊔ c]; each side's atoms
   must be found among the other's. *)
and level_equal st level (left_constant, left_atoms)
    (right_constant, right_atoms) =
  let included atoms others =
    List.for_all
      (fun (atom, offset) ->
        List.exists
          (fun (other, other_offset) ->
            offset = other_offset && same st level atom other)
          others)
      atoms
  in
  left_constant = right_constant
  && List.length left_atoms = List.length right_atoms
  && included left_atoms right_atoms
  && included right_atoms left_atoms

and unify_level st (mode @ local) level left right =
  let left_view = level_view st left in
  let right_view = level_view st right in
  if not (level_equal st level left_view right_view) then
    let rec has_meta = function
      | Meta _ -> true
      | Var _ | Def _ | Con _ | Lit _
      | Sort
          ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
          | Level_universe | Size_universe ) ->
          false
      | Lam (_, body) | Proj (body, _, _) -> has_meta body
      | Pi (_, left, right) | App (left, right) ->
          has_meta left || has_meta right
      | Sort (Universe body | Proposition body | Strict body) -> has_meta body
    in
    (* A call stuck on a variable can still change once a metavariable among
       its arguments is solved, so the equation waits for that. *)
    let flexible (atom, _) =
      match force st atom with
      | VFlex _ -> true
      | VBlocked (_, _, blocker) when blocker <> rigid -> true
      | VBlocked _ as stuck -> has_meta (quote st level stuck)
      | _ -> false
    in
    let has_flexible (_, atoms) = List.exists flexible atoms in
    (* [meta + offset = other] has the solution [other - offset] when every
       component of the other level is at least [offset]. *)
    let subtract (constant, atoms) offset =
      if
        List.for_all (fun (_, existing) -> existing >= offset) atoms
        && (constant >= offset || (constant = 0 && atoms <> []))
      then
        Some
          (level_make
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
          tick st;
          other_offset <= offset
          &&
          match force st atom with
          | VFlex (other, _) -> other = meta
          | _ -> false)
        atoms
    in
    let assign (constant, atoms) other =
      match atoms with
      | [ (atom, offset) ] when constant = 0 || constant <= offset -> (
          match force st atom with
          | VFlex (meta, _) when among meta offset other -> false
          | VFlex (meta, spine) -> (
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
            tick st;
            match atom with VRigid (j, []) -> i = j && a < b | _ -> false)
          targets
      in
      let rec remaining meta = function
        | [] -> (
            match meta with
            | Some entry -> assign (0, [ entry ]) target
            | None -> false)
        | ((VFlex _, _) as entry) :: rest when Option.is_none meta ->
            remaining (Some entry) rest
        | (VRigid (i, []), a) :: rest when raised i a -> remaining meta rest
        | _ -> false
      in
      constant = 0
      && List.compare_length_with atoms 2 >= 0
      && List.for_all
           (function VRigid (_, []), _ -> true | _ -> false)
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
          match force st atom with
          | VBlocked (id, spine, blocker) ->
              if not (use_injectivity st level id spine blocker zero_level) then
                postpone st Solve level left right
          | _ -> unify st Solve level atom zero_level)
      | atoms ->
          List.iter
            (fun (atom, _) -> unify st Solve level atom zero_level)
            atoms
    in
    if not (can_solve mode) then raise Mismatch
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
    else raise Mismatch

(* [a = a ⊔ b] constrains [b] without choosing it. The reciprocal
   equation [b = a ⊔ b] makes [a = b] necessary. For a local variable
   and an applied meta, require that variable in the same variable
   spine on both bounds, even when extra binders surround one of them. *)
and absorb_level_maximum st level left right =
  (* Check syntax only. Pending applications need not yet be reducible. *)
  let same a b =
    match (a, b) with
    | VRigid (x, []), VRigid (y, []) -> x = y
    | VLevel (0, [ (VRigid (x, []), 1) ]), VLevel (0, [ (VRigid (y, []), 1) ])
      ->
        x = y
    | VFlex (x, xs), VFlex (y, ys) when x = y ->
        List.equal
          (fun x y ->
            tick st;
            match (x, y) with
            | EApp (VRigid (i, [])), EApp (VRigid (j, [])) -> i = j
            | EApp (VFlex (i, [])), EApp (VFlex (j, [])) ->
                i = j && meta_frozen st i
            | _ -> false)
          xs ys
    | _ -> false
  in
  let supported a b =
    match (a, b) with
    | VFlex (x, []), VFlex (y, (_ :: _ as args))
    | VFlex (y, (_ :: _ as args)), VFlex (x, [])
      when x < y && meta_frozen st x && st.metas.(x).kept
           && not st.metas.(y).kept ->
        (* Rescoping prepends generalized parameters to the reversed
           spine. Require distinct frozen parameters followed by ordinary
           binders, and the level itself in the parameter prefix. *)
        let rec variables limit = function
          | [] -> true
          | EApp (VRigid (i, [])) :: rest when i >= 0 && i < limit ->
              tick st;
              variables i rest
          | _ -> false
        in
        let rec parameters limit found = function
          | EApp (VFlex (i, [])) :: rest
            when i < limit && meta_frozen st i && st.metas.(i).kept ->
              tick st;
              parameters i (found || i = x) rest
          | rest -> found && variables level rest
        in
        parameters y false args
    | VFlex (x, xs), VFlex (y, ys) ->
        (* Two applied metas can share a level when their arguments
           name the same distinct slots in binder order. *)
        let rec aligned limit xs ys =
          match (xs, ys) with
          | [], [] -> true
          | EApp (VRigid (i, [])) :: xs, EApp (VRigid (j, [])) :: ys ->
              tick st;
              i = j && i >= 0 && i < limit && aligned i xs ys
          | _ -> false
        in
        x <> y && aligned level xs ys
    | VRigid (x, []), VFlex (_, args)
    | VFlex (_, args), VRigid (x, [])
    | VLevel (0, [ (VRigid (x, []), 1) ]), VFlex (_, args)
    | VFlex (_, args), VLevel (0, [ (VRigid (x, []), 1) ]) ->
        (* Generalization can append earlier slots after written binders.
           Keep the ordered walk cheap and check the whole permutation
           for duplicates only when it encounters an inversion. *)
        let rec absent y = function
          | [] -> true
          | EApp (VRigid (z, [])) :: tail ->
              tick st;
              y <> z && absent y tail
          | _ -> false
        in
        let rec permuted found = function
          | [] -> found
          | EApp (VRigid (y, [])) :: rest when y >= 0 && y < level ->
              tick st;
              absent y rest && permuted (found || x = y) rest
          | _ -> false
        in
        let rec binds limit found = function
          | [] -> found
          | EApp (VRigid (y, [])) :: rest when y >= 0 && y < limit ->
              tick st;
              binds y (found || x = y) rest
          | EApp (VRigid (y, [])) :: _ when y > limit && y < level ->
              permuted false args
          | _ -> false
        in
        binds level false args
    | _ -> false
  in
  (* Preserve the successor as part of the bound. Both equations must
     contain the same maximum, including the offset on the same slot. *)
  let bounds = function
    | VLevel (0, [ (a, 0); (b, 0) ]) -> Some (a, b)
    | VLevel (0, [ ((VFlex _ as m), 0); ((VRigid (_, []), 1) as atom) ])
    | VLevel (0, [ ((VRigid (_, []), 1) as atom); ((VFlex _ as m), 0) ]) ->
        Some (m, VLevel (0, [ atom ]))
    | _ -> None
  in
  (* Two different atoms equal to the same three-way maximum must
     coincide. Keep the third atom in the delayed equation. *)
  let triple single a b c =
    let rec find remaining = function
      | _ when remaining = 0 -> false
      | [] -> false
      | (eq : postponed) :: rest ->
          tick st;
          let candidate other = function
            | VLevel (0, [ (x, 0); (y, 0); (z, 0) ])
              when same x a && same y b && same z c
                   && (same other a || same other b || same other c)
                   && (not (same single other))
                   && supported single other ->
                unify st Solve level single other;
                true
            | _ -> false
          in
          (not eq.guarded)
          && (candidate eq.left eq.right || candidate eq.right eq.left)
          || find (remaining - 1) rest
    in
    find 32 st.postponed
  in
  let meet single maximum =
    match maximum with
    | VLevel
        (0, [ ((VFlex _ as a), 0); ((VFlex _ as b), 0); ((VFlex _ as c), 0) ])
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
                  tick st;
                  (not equation.guarded)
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
  | (VFlex _ | VRigid (_, []) | VLevel (0, [ (VRigid (_, []), 1) ])), _ ->
      meet left right
  | _, (VFlex _ | VRigid (_, []) | VLevel (0, [ (VRigid (_, []), 1) ])) ->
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
      tick st;
      match term with
      | Pi (_, _, body) when skip > 0 -> telescope (skip - 1) remaining body
      | Pi (binder, _, body)
        when remaining > 0 && not (binder.irrelevant || binder.erased) ->
          telescope 0 (remaining - 1) body
      | Sort (Universe _) -> skip = 0 && remaining = 0
      | _ -> false
    in
    count > 0
    && (not (rewriting_active st))
    && (not (global st data).sealed)
    && (not (global st id).sealed)
    && telescope (parameters + 1) count (global st id).type_
  in
  let rec rigid_arguments count = function
    | [] -> true
    | EApp _ :: rest -> rigid_arguments (count + 1) rest
    | [ EProj (field, id) ] -> (
        match projection with
        | None -> false
        | Some lookup -> (
            match lookup id with
            | Some (data, index) when field = index -> (
                match (global st data).definition with
                | Datatype ({ record = true; defined = true; _ } as info) ->
                    field >= 0
                    && field < Array.length info.projections
                    && info.projections.(field) = id
                    && (not (irrelevant_field info field))
                    && (info.eta || applied_family data info.parameters id count)
                | _ -> false)
            | _ -> false))
    | EProj _ :: _ -> false
  in
  let rigid_head id =
    match (global st id).definition with
    | Datatype _ -> true
    (* A rewrite rule can erase an argument once its pattern matches. *)
    | Axiom -> rewrite_rules_for st id = []
    | _ -> false
  in
  let rigid_constructor id =
    let info = datatype_info st (constructor_info st id).datatype in
    (not info.record) && rewrite_rules_for st id = []
  in
  let neutral id arguments blocker =
    blocker = rigid
    && (clause_neutral st id
       ||
       match ((global st id).definition, arguments) with
       | ( Function { builtin = Some (Nat_plus | Nat_times); _ },
           [ EApp _; EApp left ] ) -> (
           match force st left with VRigid (_, []) -> true | _ -> false)
       | _ -> false)
    && rewrite_rules_for st id = []
    && List.for_all (function EApp _ -> true | EProj _ -> false) arguments
    && nonvariant_arguments st id = 0
  in
  let rigid_type =
    match value with
    | VDef (id, arguments) ->
        rigid_head id
        && List.for_all (function EApp _ -> true | EProj _ -> false) arguments
    | VCon (id, _ :: _) -> rigid_constructor id
    | VBlocked (id, arguments, blocker) -> neutral id arguments blocker
    | VRigid (_, EApp _ :: _) -> true
    (* The sort of [λ i → A i → Set _] compares [?p Γ] directly
       with [a ⊔ lsuc (?l Γ i)]. The level [a] is already in Γ.
       Drop just the last binder from [?l], leaving the endpoints
       to determine its value. Avoid pruning arbitrary level bounds. *)
    | VLevel (0, [ (x, a); (y, b) ]) -> (
        match (force st x, a, force st y, b) with
        | VRigid (local, []), 0, VFlex (other, args), 1
        | VFlex (other, args), 1, VRigid (local, []), 0 ->
            other <> meta && full_context level args
            && full_context (level - 1) spine
            && local < level - 1
        | VRigid (local, []), 1, VFlex (other, args), 1
        | VFlex (other, args), 1, VRigid (local, []), 1 ->
            (* [?p Γ = lsuc (a ⊔ ?b Γ i)] also fixes a single universe.
               Generalization can move [i] past earlier arguments. Removing
               exactly that slot must recover the complete outer context. *)
            let rec extended size = function
              | EApp (VRigid (i, [])) :: rest ->
                  tick st;
                  if i = level - 1 then full_context size rest
                  else size > 0 && i = size - 1 && extended (size - 1) rest
              | _ -> false
            in
            other <> meta
            && local < level - 1
            && full_context (level - 1) spine
            && extended (level - 1) args
        | _ -> false)
    | VSort (VUniverse _ | VProposition _ | VStrict _) | VPi _ -> true
    | _ -> false
  in
  if (not rigid_type) || st.metas.(meta).frozen || full_context level spine then
    false
  else
    match argument_heads st [] 0 true spine with
    | Variables (_, allowed, true) ->
        let solved = st.solved in
        let rec restrict scope (allowed @ local) argument =
          tick st;
          enter st;
          (match force st argument with
          | VFlex (other, spine)
            when other <> meta && not st.metas.(other).frozen -> (
              match argument_heads st [] 0 true spine with
              | Variables (arity, heads, true) ->
                  narrow st other arity heads (stack_ fun head ->
                      contains st head allowed)
              | _ -> ())
          | VDef (id, arguments) ->
              if rigid_head id then restrict_arguments scope allowed arguments
          | VCon (id, fields) when rigid_constructor id ->
              restrict_fields scope allowed fields
          | VBlocked (id, arguments, blocker) ->
              if neutral id arguments blocker then
                restrict_arguments scope allowed arguments
          | VRigid (head, (EApp _ :: _ as arguments)) ->
              (* [?g f x = f x (?z f x y)] forces [?z] to ignore [y]. *)
              if contains st head allowed && rigid_arguments 0 arguments then
                restrict_arguments scope allowed arguments
          | VSort (VUniverse inner | VProposition inner | VStrict inner) ->
              restrict scope allowed inner
          | VLevel (_, atoms) -> restrict_atoms scope allowed atoms
          | VLam (_, body) ->
              restrict (scope + 1)
                (stack_ (scope :: allowed))
                (instantiate st body (VRigid (scope, [])))
          | VPi (_, domain, body) ->
              restrict scope allowed domain;
              restrict (scope + 1)
                (stack_ (scope :: allowed))
                (instantiate st body (VRigid (scope, [])))
          | _ -> ());
          st.depth <- st.depth - 1
        and restrict_fields scope (allowed @ local) = function
          | [] -> ()
          | field :: rest ->
              restrict scope allowed field;
              restrict_fields scope allowed rest
        and restrict_arguments scope (allowed @ local) = function
          | [] -> ()
          | EApp argument :: rest ->
              restrict scope allowed argument;
              restrict_arguments scope allowed rest
          | EProj _ :: _ -> ()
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
  if not st.metas.(meta).frozen then
    match argument_heads st [] 0 true spine with
    | Variables (arity, arguments, false) ->
        let mentioned = free_variables level (quote st level value) in
        narrow st meta arity arguments (stack_ fun head ->
            contains st head mentioned)
        [@nontail]
    | Rigidly_blocked_argument | Unsupported_argument -> (
        (* The outermost projection makes the neutral argument collector
           stop before its first argument. No variable in the right-hand
           side can change that result. Leave the equation for retry. *)
        match spine with
        | EProj _ :: _
          when st.operand_capture = None && not (rewriting_active st) ->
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
  match (global st head).definition with
  | Function { builtin = None; _ } -> true
  | _ -> false

(* Postulates and datatypes are neutral at every arity. *)
and type_former st head =
  match (global st head).definition with
  | Axiom | Datatype _ -> true
  | _ -> false

and rigid_outside st level mentioned value =
  (* Whether a variable outside the result occurs definitely rigidly.
     Bound variables of lambdas and function types never count. Arguments
     of a call blocked on a metavariable or on missing clauses may still
     disappear. An irrelevant argument is equal to every other value of
     its type, so its variables are not definitely rigid either. Upstream
     calls this [rigidVarsNotContainedIn]. *)
  let rec forbidden scope value =
    tick st;
    enter st;
    let found =
      match force st value with
      | VCall _ | VField_transport _ -> assert false
      | VRigid (head, spine) ->
          (head < level && not (contains st head mentioned))
          || forbidden_spine scope spine
      | VDef (head, _) when head = erased -> false
      | VDef (_, spine) -> forbidden_spine scope spine
      | VBlocked (_, spine, blocker) ->
          blocker = rigid && forbidden_spine scope spine
      | VCon (_, fields) -> List.exists (forbidden scope) fields
      | VLam (_, body) -> under scope body
      | VPi (_, domain, body) -> forbidden scope domain || under scope body
      | VSort
          (VUniverse sort_level | VProposition sort_level | VStrict sort_level)
        ->
          forbidden scope sort_level
      | VLevel (_, atoms) ->
          List.exists (fun (atom, _) -> forbidden scope atom) atoms
      | VSort
          ( VOmega _ | VStrict_omega _ | VProposition_omega _
          | VInterval_universe | VLevel_universe | VSize_universe )
      | VLit _ | VFlex _ ->
          false
    in
    st.depth <- st.depth - 1;
    found
  and under scope body =
    forbidden (scope + 1) (instantiate st body (VRigid (scope, [])))
  and forbidden_spine scope = function
    | [] -> false
    | EApp argument :: rest ->
        forbidden scope argument || forbidden_spine scope rest
    | EProj _ :: rest -> forbidden_spine scope rest
  in
  (* A neutral head contributes only its arguments. *)
  match value with
  | VDef (head, spine) when head <> erased -> forbidden_spine level spine
  | VBlocked (_, spine, blocker) when blocker = rigid ->
      forbidden_spine level spine
  | _ -> forbidden level value

and prune_neutral_arguments st level meta spine value =
  let mentioned = free_variables level (quote st level value) in
  let rec collect (arguments @ local) arity spine @ local =
    match spine with
    | [] -> exclave_ Some (arity, arguments)
    | EApp argument :: rest -> (
        tick st;
        let argument =
          match force st argument with
          | VDef (id, spine) as applied when path_application st id ->
              (* An interval application and subsequent projections
                 preserve the head of a path variable. For a blocked
                 call keep the actual interval argument. Never prune
                 through a matchable path constructor. *)
              let rec neutral = function
                | EProj _ :: rest ->
                    tick st;
                    neutral rest
                | [ EApp point; EApp path; _; _; _; _ ] as base -> (
                    match force st path with
                    | VRigid _ as path -> path
                    | VBlocked _ as path when base == spine ->
                        apply st path point
                    | _ -> applied)
                | _ -> applied
              in
              neutral spine
          | value -> value
        in
        let keep =
          match argument with
          | VBlocked (id, eliminations, blocker)
            when blocker < rigid && path_application st id ->
              let rec result = function
                | EProj _ :: rest ->
                    tick st;
                    result rest
                | [ EApp point; EApp path; _; _; _; _ ] -> (
                    (* A recursive or abstract path is neutral while its
                       clauses are unavailable. Reversing the interval
                       preserves the same rigid variable. The definition
                       may discard its ordinary arguments. *)
                    match force st path with
                    | VBlocked (fn, _, wait)
                      when wait = blocker
                           && undefined_function wait = fn
                           && clause_neutral st fn -> (
                        let point = force st point in
                        let coordinate =
                          match interval_view st point with
                          | Interval_complement inner -> force st inner
                          | _ -> point
                        in
                        match coordinate with
                        | VRigid (i, []) -> This (contains st i mentioned)
                        | _ -> Null)
                    | _ -> Null)
                | _ -> Null
              in
              result eliminations
          | VRigid (head, _) -> This (contains st head mentioned)
          | VBlocked (head, _, blocker)
            when blocker = rigid && clause_neutral st head ->
              This (not (rigid_outside st level mentioned argument))
          | VDef (head, _) when head <> erased && type_former st head ->
              This (not (rigid_outside st level mentioned argument))
          | VPi _ | VSort _ ->
              This (not (rigid_outside st level mentioned argument))
          | _ -> Null
        in
        match keep with
        | This keep -> exclave_ collect (keep :: arguments) (arity + 1) rest
        | Null -> None)
    | EProj _ :: _ -> None
  in
  match collect [] 0 spine with
  | None -> ()
  | Some (arity, arguments) ->
      narrow st meta arity arguments (fun keep -> keep) [@nontail]

and narrow :
    'a.
    t -> int -> int -> 'a list @ local -> ('a @ local -> bool) @ local -> unit =
 fun st meta arity arguments keep ->
  let rec drops (arguments @ local) =
    match arguments with
    | [] -> false
    | argument :: rest -> (not (keep argument)) || drops rest
  in
  if (not (contains st meta st.preserved_meta_scopes)) && drops arguments then (
    let origin = st.origin in
    st.origin <- st.metas.(meta).origin;
    let restricted = fresh_meta_born st st.metas.(meta).birth in
    (* The new head still represents the same evidence obligation.
       Assignment must use only the arguments retained below. *)
    if st.metas.(meta).irrelevant_goal then mark_irrelevant_goal st restricted;
    st.origin <- origin;
    let rec apply body index (arguments @ local) =
      match arguments with
      | [] -> body
      | argument :: rest ->
          let body = if keep argument then App (body, Var index) else body in
          apply body (index - 1) rest
    in
    let body = apply (Meta restricted) (arity - 1) arguments in
    ignore (install st meta arity body))

(* Solve [meta spine := value] when the spine is a pattern and the value stays
   within the metavariable's scope. *)
and assign st level meta spine value =
  if st.metas.(meta).frozen then false
  else
    let depth = st.depth in
    try
      if full_context level spine then
        let body =
          match quote_full_solution st meta level value with
          | This body -> body
          | Null -> rename_full st meta level value
        in
        install st meta level body
      else
        match rename_pattern st meta level spine value with
        | None -> project_kept_argument st meta spine value
        | Some { arity; body } -> install st meta arity body
    with Exit ->
      st.depth <- depth;
      false

(* A generalizable variable is an explicit parameter of the eventual
   signature. Return its unique occurrence in an otherwise non-pattern
   spine. Once frozen, the result may select fields of that parameter.
   Rebuild the reversed projections from the slot outward. An application
   would need a separate scope check for its argument. *)
and project_kept_argument st meta spine = function
  | VFlex (parameter, projections)
    when parameter < meta && st.metas.(parameter).kept
         && (projections = [] || st.metas.(parameter).frozen)
         && not st.metas.(meta).kept ->
      let rec select slot = function
        | [] -> Var slot
        | EApp _ :: _ -> raise Exit
        | EProj (field, projection) :: rest ->
            tick st;
            enter st;
            let record = select slot rest in
            st.depth <- st.depth - 1;
            Proj (record, field, projection)
      in
      let rec find arity position = function
        | [] -> (
            match position with
            | Null -> false
            | This slot -> install st meta arity (select slot projections))
        | EApp (VFlex (argument, [])) :: rest when argument = parameter -> (
            tick st;
            match position with
            | Null -> find (arity + 1) (This arity) rest
            | This _ -> false)
        | EApp _ :: rest ->
            tick st;
            find (arity + 1) position rest
        | EProj _ :: _ -> false
      in
      find 0 Null spine
  | _ -> false

and install st meta domain body =
  let rec wrap count term =
    if count = 0 then term else wrap (count - 1) (Lam (solution_binder, term))
  in
  set_solution st meta (eval st [] (wrap domain body));
  true

let convertible st level left right = same st level left right

let equate st level left right =
  let depth = st.depth in
  try with_record_lines st (fun () -> unify st Solve level left right)
  with Mismatch ->
    st.depth <- depth;
    raise Mismatch

let rec applied st count = function
  | [] -> count = 0
  | EApp _ :: rest when count > 0 ->
      tick st;
      applied st (count - 1) rest
  | _ -> false

let record_fields st constructor spine =
  let rec parameters type_ = function
    | [] -> type_
    | EApp value :: rest -> (
        tick st;
        match force st type_ with
        | VPi (_, _, codomain) ->
            parameters (instantiate st codomain value) rest
        | _ -> raise (Internal "record parameter telescope"))
    | EProj _ :: _ -> raise (Internal "record parameter projection")
  in
  parameters (global st constructor).type_value (List.rev spine)

(* Eta makes all values of a record equal when every relevant field is
   itself a singleton, as in [Lift ℓ ⊤]. Open dependent fields and function
   results with fresh variables. Stop at recursive record types. *)
let eta_unit_type st level type_ =
  let rec check level (seen @ local) type_ =
    match force st type_ with
    | VPi (_, _, codomain) ->
        tick st;
        enter st;
        let result =
          check (level + 1) seen (instantiate st codomain (VRigid (level, [])))
        in
        st.depth <- st.depth - 1;
        result
    | VDef (id, spine) -> (
        match (global st id).definition with
        | Datatype
            {
              record = true;
              eta = true;
              defined = true;
              indices = 0;
              constructors = [| constructor |];
              projections;
              irrelevant;
              parameters;
              _;
            }
          when Array.length projections = Array.length irrelevant
               && applied st parameters spine ->
            if
              Array.for_all
                (fun field ->
                  tick st;
                  field)
                irrelevant
            then true
            else if contains st id seen then false
            else
              let type_ = record_fields st constructor spine in
              enter st;
              let seen = stack_ (id :: seen) in
              let result = fields level seen irrelevant 0 type_ in
              st.depth <- st.depth - 1;
              result
        | _ -> false)
    | _ -> false
  and fields level (seen @ local) irrelevant index type_ =
    if index = Array.length irrelevant then true
    else (
      tick st;
      match force st type_ with
      | VPi (_, domain, codomain) ->
          (irrelevant.(index) || check level seen domain)
          && fields (level + 1) seen irrelevant (index + 1)
               (instantiate st codomain (VRigid (level, [])))
      | _ -> raise (Internal "record field telescope"))
  in
  check level [] type_

(* The unique inhabitant needs only introductions: record constructors and
   lambdas. Use the same fresh variables as the singleton test for dependent
   field types. The resulting terms do not refer to those variables. *)
let singleton_term st level type_ =
  let rec construct level type_ =
    tick st;
    enter st;
    let term =
      match force st type_ with
      | VPi (binder, _, codomain) ->
          Lam
            ( binder,
              construct (level + 1)
                (instantiate st codomain (VRigid (level, []))) )
      | VDef (id, spine) ->
          let info = datatype_info st id in
          let constructor = info.constructors.(0) in
          fields level info.irrelevant 0
            (record_fields st constructor spine)
            (Con constructor)
      | _ -> raise (Internal "singleton type")
    in
    st.depth <- st.depth - 1;
    term
  and fields level irrelevant index type_ term =
    if index = Array.length irrelevant then term
    else (
      tick st;
      match force st type_ with
      | VPi (_, domain, codomain) ->
          let field =
            if irrelevant.(index) then Def erased else construct level domain
          in
          fields (level + 1) irrelevant (index + 1)
            (instantiate st codomain (VRigid (level, [])))
            (App (term, field))
      | _ -> raise (Internal "record field telescope"))
  in
  if eta_unit_type st level type_ then Some (construct level type_) else None

(* [left = right] waits until [left] is no longer a metavariable, and is
   then checked as any postponed equation. *)
let postpone_guarded st level left right =
  st.postponed <-
    {
      level;
      left;
      right;
      origin = st.origin;
      inversion = st.inversion_depth;
      arguments = st.argument_depth;
      guarded = true;
    }
    :: st.postponed

let waits_on_guard st (equation : postponed) =
  equation.guarded
  && match force st equation.left with VFlex _ -> true | _ -> false

(* Run [run] and keep what it does, unless it raises: then its
   assignments, new metavariables, and postponed equations are undone, as
   for a failed [trial]. *)
let undo_on_error st run =
  let outer = st.solution_trail in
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
        (fun (meta, previous) -> st.metas.(meta).solution <- previous)
        (Option.get st.solution_trail);
      if st.meta_count > count then
        Array.fill st.metas count (st.meta_count - count) (dummy_meta ());
      st.meta_count <- count;
      st.solved <- solved;
      st.postponed <- postponed;
      st.depth <- depth;
      st.origin <- origin;
      st.solution_trail <- outer;
      raise error

(* Run [retried] on a postponed equation at the inversion depth where it
   was postponed. *)
let resume st (equation : postponed) (retried @ local) =
  let depth = st.inversion_depth and arguments = st.argument_depth in
  st.argument_depth <- equation.arguments;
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
    | EApp argument :: rest -> (
        tick st;
        match force st type_ with
        | VPi (_, _, codomain) -> result (instantiate st codomain argument) rest
        | _ -> None)
    | EProj _ :: _ -> None
  in
  let ends_in_prop head_type spine =
    match result head_type (List.rev spine) with
    | Some type_ -> (
        match force st type_ with
        | VSort (VProposition _ | VProposition_omega _) -> true
        | _ -> false)
    | None -> false
  in
  match force st type_ with
  | VDef (id, spine) | VBlocked (id, spine, _) ->
      ends_in_prop (global st id).type_value spine
  | VRigid (variable, spine) when variable >= 0 && variable < level ->
      ends_in_prop (variable_type variable) spine
  | _ -> false

(* A record type with eta whose parameters are all given. *)
let eta_record_type st id spine =
  match (global st id).definition with
  | Datatype
      {
        record = true;
        eta = true;
        defined = true;
        indices = 0;
        constructors = [| _ |];
        projections;
        irrelevant;
        parameters;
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
    tick st;
    enter st;
    let left_value = force st left and right_value = force st right in
    (match (force st type_, left_value, right_value) with
    | VPi (binder, domain, codomain), _, _
      when binder.irrelevant && st.faces.is_one >= 0
           && is_one_type st domain <> None ->
        equate_on_faces ~defer_faces st ~variable_type level
          (Option.get (is_one_type st domain))
          codomain left_value right_value
    | VPi (_, domain, codomain), _, _ ->
        (* As upstream's [compareTerm] at a function type, compare the two
           applied to a fresh variable at the codomain. *)
        let fresh = VRigid (level, []) in
        let variable_type variable =
          if variable = level then domain else variable_type variable
        in
        equate_argument st ~variable_type (level + 1)
          (instantiate st codomain fresh)
          (apply st left_value fresh)
          (apply st right_value fresh)
    | ( VDef (id, [ EApp _; EApp _; EApp family; EApp _ ]),
        (VRigid _ | VDef _ | VBlocked _ | VLam _),
        (VRigid _ | VDef _ | VBlocked _ | VLam _) )
      when id = st.faces.path && st.faces.endpoints.zero >= 0 ->
        (* Compare checked paths in the family at a fresh interval
           variable. A path constructor needs its boundary wrapper and
           cannot be applied like a neutral or a lambda. *)
        let fresh = VRigid (level, []) in
        let variable_type variable =
          if variable = level then
            (global st st.faces.endpoints.zero).type_value
          else variable_type variable
        in
        equate_argument st ~variable_type (level + 1) (apply st family fresh)
          (apply st left_value fresh)
          (apply st right_value fresh)
    | VDef (data, spine), VCon _, (VRigid _ | VDef _ | VBlocked _)
    | VDef (data, spine), (VRigid _ | VDef _ | VBlocked _), VCon _
      when eta_record_type st data spine ->
        (* At a record type with eta, upstream compares a constructor with
           a neutral value field by field, at the fields' types. *)
        let info = datatype_info st data in
        let rec fields index type_ =
          if index < Array.length info.projections then (
            tick st;
            match force st type_ with
            | VPi (_, domain, codomain) ->
                let projection = info.projections.(index) in
                let left = project st left_value index projection in
                if not (irrelevant_field info index) then
                  equate_argument st ~variable_type level domain left
                    (project st right_value index projection);
                fields (index + 1) (instantiate st codomain left)
            | _ -> raise (Internal "record field telescope"))
        in
        fields 0 (record_fields st info.constructors.(0) spine)
    | _ -> equate_neutral st ~variable_type level type_ left_value right_value);
    st.depth <- st.depth - 1)

(* [Some φ] when [type_] is [IsOne φ], the domain of [Partial φ A]. *)
and is_one_type st type_ =
  match force st type_ with
  | VDef (id, [ EApp face ]) when id = st.faces.is_one -> Some face
  | _ -> None

(* Upstream's [compareTermOnFace]: two elements of [Partial φ A] are equal
   when they agree wherever [φ] holds. For each assignment of endpoints to
   variables that makes a conjunction of [φ] true, both sides are applied to
   the canonical proof there and compared at the codomain. A face that waits
   for a metavariable is not compared here, so the comparison fails. *)
and equate_on_faces ~defer_faces st ~(variable_type @ local) level face codomain
    left right =
  match face_maps st face with
  | None -> raise Mismatch
  | Some maps ->
      let proof = VDef (erased, []) in
      let names = st.faces.endpoints in
      compare_faces st names level maps left right (fun map left right ->
          let type_ =
            substitute_faces st names level map (instantiate st codomain proof)
          in
          (* A final local system can need its use to determine the face
             before the clauses are installed. Save the equation after
             endpoint substitution and proof application. Only a solving
             comparison may wait for that definition. *)
          let pending value =
            match force st value with
            | VBlocked (_, _, blocker) ->
                is_undefined blocker && settled st blocker <> rigid
            | _ -> false
          in
          let depth = st.depth in
          match equate_argument st ~variable_type level type_ left right with
          | () -> ()
          | exception Mismatch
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
        match force st value with
        | VDef (id, [ EApp inner ]) when id = erased -> inner
        | value -> value
      in
      ignore (try_equate st level (proof left_value) (proof right_value))
  | VRigid (left, _), VRigid (right, _)
    when left >= 0 && left < level && right >= 0 && right < level
         && eta_unit_type st level type_ ->
      ()
  (* A neutral transport or a call stuck on a variable also inhabits
     the unique element. Keep calls waiting for a meta on the retry path. *)
  | (VRigid (variable, _), VDef (id, _) | VDef (id, _), VRigid (variable, _))
    when id >= 0 && variable >= 0 && variable < level
         && eta_unit_type st level type_ ->
      ()
  | VRigid (variable, _), VBlocked (_, _, blocker)
  | VBlocked (_, _, blocker), VRigid (variable, _)
    when blocker = rigid && variable >= 0 && variable < level
         && eta_unit_type st level type_ ->
      ()
  | VRigid (head, left), VRigid (other, right)
    when head = other && head >= 0 && head < level ->
      ignore
        (equate_spine st ~variable_type level (variable_type head) left right)
  | VDef (head, left), VDef (other, right)
  | VBlocked (head, left, _), VBlocked (other, right, _)
    when head = other
         &&
         match (left_value, right_value) with
         | VBlocked (_, _, left), VBlocked (_, _, right) ->
             left = rigid && right = rigid
         | _ -> true ->
      ignore
        (equate_spine st ~variable_type level (global st head).type_value left
           right)
  | VCon (constructor, left), VCon (other, right) when constructor = other ->
      let info = constructor_info st constructor in
      let constructor_type =
        match force st type_ with
        | VDef (data, spine) when data = info.datatype ->
            let datatype = datatype_info st data in
            if
              (not datatype.defined)
              || info.parameters <> datatype.parameters
              || not (applied st (datatype.parameters + datatype.indices) spine)
            then raise Mismatch;
            let rec parameters remaining type_ = function
              | _ when remaining = 0 -> type_
              | EApp value :: rest -> (
                  match force st type_ with
                  | VPi (_, _, codomain) ->
                      parameters (remaining - 1)
                        (instantiate st codomain value)
                        rest
                  | _ -> raise Mismatch)
              | _ -> raise Mismatch
            in
            parameters info.parameters (global st constructor).type_value
              (List.rev spine)
        | _ -> raise Mismatch
      in
      let rec fields count left right =
        match (left, right) with
        | [], [] when count = 0 -> constructor_type
        | a :: left, b :: right when count > 0 -> (
            tick st;
            enter st;
            let field = fields (count - 1) left right in
            match force st field with
            | VPi (_, domain, codomain) ->
                let #(x, y) =
                  if constructor = st.nat_suc then cancel_offsets st a b
                  else #(a, b)
                in
                equate_argument st ~variable_type level domain x y;
                let result = instantiate st codomain a in
                st.depth <- st.depth - 1;
                result
            | _ -> raise Mismatch)
        | _ -> raise Mismatch
      in
      if not (same st level (fields info.fields left right) type_) then
        raise Mismatch
  | _ -> raise Mismatch

(* Compare two spines of one head of type [type_], innermost argument
   first, and return the type of the applications. An irrelevant argument
   needs no comparison. *)
and equate_spine ?(defer_faces = false) st ~(variable_type @ local) level type_
    left right =
  match (left, right) with
  | [], [] -> type_
  | EApp a :: left, EApp b :: right -> (
      tick st;
      enter st;
      let type_ =
        equate_spine ~defer_faces st ~variable_type level type_ left right
      in
      match force st type_ with
      | VPi (binder, domain, codomain) ->
          if not binder.irrelevant then
            equate_argument ~defer_faces st ~variable_type level domain a b;
          let result = instantiate st codomain a in
          st.depth <- st.depth - 1;
          result
      | _ -> raise Mismatch)
  | _ -> raise Mismatch

(* The caller has checked that both values are types. Start with ordinary
   conversion, including solving the constructor's inferred parameters.
   A failed comparison can use the telescope of a datatype, or under Cubical
   Agda of a postulate, to give its arguments a common type. *)
let equate_types st ~(variable_type @ local) level left right =
  match equate st level left right with
  | () -> ()
  | exception Mismatch -> (
      let depth = st.depth in
      try
        match (force st left, force st right) with
        | VDef (id, left), VDef (other, right) when id = other -> (
            let entry = global st id in
            let at_telescope ~defer_faces =
              match
                force st
                  (equate_spine ~defer_faces st ~variable_type level
                     entry.type_value left right)
              with
              | VSort _ -> ()
              | _ -> raise Mismatch
            in
            match entry.definition with
            | Datatype _ -> at_telescope ~defer_faces:false
            (* Under Cubical Agda, a postulated type former such as [Sub]
               or [PathP] can take partial elements, which only the types
               compare where their faces hold. *)
            | Axiom when st.faces.is_one >= 0 -> at_telescope ~defer_faces:true
            | _ -> raise Mismatch)
        | _ -> raise Mismatch
      with Mismatch ->
        st.depth <- depth;
        raise Mismatch)

(* Upstream retries a postponed equation at its type. The unifier does not
   record that type, but two applications of one global head, or two calls
   stuck on variables, have the head's type: when the untyped comparison
   fails, their arguments are compared at the head's domains, as
   [equate_argument] does. A variable head has no recorded type here. *)
let equate_retried st (equation : postponed) =
  let level = equation.level in
  match equate st level equation.left equation.right with
  | () -> ()
  | exception Mismatch -> (
      let depth = st.depth in
      try
        let left_value = force st equation.left
        and right_value = force st equation.right in
        match (left_value, right_value) with
        | VDef (head, left), VDef (other, right)
        | VBlocked (head, left, _), VBlocked (other, right, _)
          when head = other
               &&
               match (left_value, right_value) with
               | VBlocked (_, _, left), VBlocked (_, _, right) ->
                   left = rigid && right = rigid
               | _ -> true ->
            ignore
              (equate_spine st
                 ~variable_type:(fun _ -> raise Mismatch)
                 level (global st head).type_value left right)
        | _ -> raise Mismatch
      with Mismatch ->
        st.depth <- depth;
        raise Mismatch)

(* An unsolved blocker keeps this PathP application stuck. Opposite a
   neutral application of the same primitive, only [assign_path] could
   make progress. It needs exactly six arguments, and every argument of
   the path meta must force to a bare variable. A projection on a rigid
   variable can never disappear. Limit the search for such a witness.
   Recheck the solution on every pass, including after a rollback. *)
let waits_on_path st (equation : postponed) =
  let rec projected n = function
    | _ when n = 0 -> false
    | EProj _ :: _ | EApp (VRigid (_, _ :: _)) :: _ -> true
    | EApp _ :: rest -> projected (n - 1) rest
    | [] -> false
  in
  match (equation.left, equation.right) with
  | VBlocked (op, spine, m), VDef (other, _)
  | VDef (other, _), VBlocked (op, spine, m)
    when op = other && op >= 0 && m >= 0
         && st.metas.(m).solution = None
         && path_application st op && st.operand_capture = None
         && not (rewriting_active st) -> (
      match spine with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ -> true
      | [ EApp (VRigid (_, [])); EApp (VFlex (p, args)); _; _; _; _ ] ->
          p = m && projected 8 args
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
    (fun (equation : postponed) ->
      tick st;
      if
        awake equation
        && not (waits_on_guard st equation || waits_on_path st equation)
      then
        match
          trial ~commit:true st (fun () ->
              resume st equation (fun () -> equate_retried st equation))
        with
        | Different -> raise Mismatch
        | Fits | Waits -> ())
    (List.rev st.postponed)

(* Retry postponed equations until none makes progress. A definite failure
   returns the offending equation; undecided ones stay postponed. *)
let retry st =
  let failed = ref None in
  let progress = ref true in
  while !progress && !failed = None && st.postponed <> [] do
    let pending = List.rev st.postponed in
    let solved = st.solved in
    st.postponed <- [];
    List.iter
      (fun (equation : postponed) ->
        if waits_on_guard st equation then
          st.postponed <- equation :: st.postponed
        else if !failed = None && waits_on_path st equation then (
          tick st;
          st.postponed <- equation :: st.postponed)
        else if !failed = None then (
          let origin = st.origin in
          st.origin <- equation.origin;
          (try resume st equation (fun () -> equate_retried st equation)
           with Mismatch -> failed := Some equation);
          st.origin <- origin))
      pending;
    progress :=
      st.solved <> solved || List.length st.postponed < List.length pending
  done;
  !failed

(* After eta-expanding a record variable, a use of a sibling field does
   not mention this field. A bare occurrence still uses the whole record. *)
let rec uses_field child index field = function
  | Var other -> index = other
  | Proj (Proj (Var source, parent, _), other, _)
    when source = index && parent = field -> (
      match child with None -> true | Some nested -> nested = other)
  | Proj (Var source, other, _) when source = index -> field = other
  | Def _ | Con _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> uses_field child (index + 1) field body
  | Pi (binder, domain, body) ->
      binder_uses (uses_field child index field) binder
      || uses_field child index field domain
      || uses_field child (index + 1) field body
  | App (fn, argument) ->
      uses_field child index field fn || uses_field child index field argument
  | Proj (record, _, _) -> uses_field child index field record
  | Sort (Universe level | Proposition level | Strict level) ->
      uses_field child index field level
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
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
          tick st;
          exclave_ (x = y) :: common xs ys
      | _ -> []
    in
    if st.metas.(meta).kept || st.metas.(meta).frozen then false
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
    | Some (data, index) when index = field && eta_record st data ->
        let info = datatype_info st data in
        info.defined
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
    match force st argument with
    | VRigid (source, [ EProj (child, nested); EProj (field, id) ])
      when relevant field id && relevant child nested -> (
        let drop other count rest =
          match argument_heads st [] 0 true rest with
          | Variables (arity, variables, true)
            when contains st source variables && contains st other variables ->
              let body = quote st level value in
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
        | EApp arg :: tail -> (
            match force st arg with
            | VRigid (other, [ EProj (j, nested'); EProj (i, id') ])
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
      | EApp argument :: _, VRigid (_, [ EApp _ ]) -> (
          match force st argument with
          | VRigid (record, [ EProj _ ]) -> #(record, true)
          | _ -> #(source, false))
      | _ -> #(source, false)
    in
    let rec absent = function
      | [ EProj (field, id) ] ->
          relevant field id
          && not
               (uses_field None
                  (level - 1 - source)
                  field (quote st level value))
      | [ EProj (child, nested); EProj (field, id) ]
        when relevant field id && relevant child nested ->
          (* In [?m g (g.snd.inv b) = g.snd.op a a], expanding the outer
             pair alone leaves [snd] on both sides. Expand its record too.
             A use of the whole [g.snd] still mentions [inv]. *)
          not
            (uses_field (Some child)
               (level - 1 - source)
               field (quote st level value))
      | _ :: rest ->
          tick st;
          absent rest
      | [] -> false
    in
    let rec collect arity (keep @ local) whole projected spine @ local =
      match spine with
      | [] -> if whole && projected then exclave_ Some (arity, keep) else None
      | EApp argument :: rest -> (
          tick st;
          match force st argument with
          | VRigid (variable, []) ->
              exclave_
              collect (arity + 1) (true :: keep)
                (whole || variable = source)
                projected rest
          | VRigid (variable, ([ EProj _ ] as field))
            when bare && arity = 0 && variable = source && absent field ->
              exclave_ collect (arity + 1) (false :: keep) whole true rest
          | VRigid (variable, EApp _ :: rest_of_field)
            when (not projected) && variable = source && absent rest_of_field ->
              exclave_ collect (arity + 1) (false :: keep) whole true rest
          | _ -> None)
      | EProj _ :: _ -> None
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
        tick st;
        match (force st field, field_variables rest) with
        | VRigid (variable, []), Some variables -> Some (variable :: variables)
        | _ -> None)
  in
  let invertible_record constructor =
    let info = constructor_info st constructor in
    eta_record st info.datatype
    && not (Array.exists Fun.id (datatype_info st info.datatype).irrelevant)
  in
  (* In [?m p (f .op (x .a) , g .op (x .b)) = p .a] neither
     component of the eta pair can supply a projection of [p].
     Invert the unique bare [p] if the remaining variables and all
     the observations in that pair are independent of it. Likewise,
     in [?m p q p.snd q.snd = p.fst] neither second field supplies
     the first. Require sibling fields of the same relevant eta record. *)
  let project_input meta spine source field id =
    let observation value =
      tick st;
      match force st value with
      | VRigid (r, [ EApp arg; EProj _ ]) when r <> source -> (
          match force st arg with
          | VRigid (s, [ EProj _ ]) -> s <> source
          | _ -> false)
      | _ -> false
    in
    let rec collect info slot at seen = function
      | [] -> seen && at >= 0 && install st meta slot (Proj (Var at, field, id))
      | EProj _ :: _ -> false
      | EApp arg :: rest -> (
          tick st;
          match force st arg with
          | VRigid (r, []) when r <> source ->
              collect info (slot + 1) at seen rest
          | VRigid (_, []) when at < 0 -> collect info (slot + 1) slot seen rest
          | VRigid (_, [ EProj (other, projection) ])
            when other <> field
                 && other < Array.length info.projections
                 && info.projections.(other) = projection
                 && not (irrelevant_field info other) ->
              collect info (slot + 1) at true rest
          | VCon (c, fs)
            when (not seen) && invertible_record c && fs <> []
                 && List.compare_length_with fs (constructor_info st c).fields
                    = 0
                 && List.for_all observation fs ->
              collect info (slot + 1) at true rest
          | _ -> false)
    in
    match projection id with
    | Some (data, index) when index = field && eta_record st data ->
        let info = datatype_info st data in
        info.defined
        && field < Array.length info.projections
        && info.projections.(field) = id
        && (not (irrelevant_field info field))
        && collect info 0 (-1) false spine
    | _ -> false
  in
  let eta_pair first =
    match projection first with
    | Some (data, 0) when eta_record st data ->
        let info = datatype_info st data in
        if
          info.defined
          && Array.length info.projections = 2
          && info.projections.(0) = first
          && not (irrelevant_field info 0 || irrelevant_field info 1)
        then Some info
        else None
    | _ -> None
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
        let same_arg a b =
          tick st;
          match (a, b) with
          | EApp a, EApp b -> (
              match (force st a, force st b) with
              | VRigid (x, []), VRigid (y, []) -> x = y
              | _ -> false)
          | _ -> false
        in
        let sibling left right =
          match (force st left, force st right) with
          | VFlex (other, EProj (1, second) :: rest), y
            when other = meta
                 && second = info.projections.(1)
                 && List.equal same_arg args rest -> (
              match (x, y) with
              | VRigid (_, []), VRigid (_, []) ->
                  assign st level meta args
                    (VCon (info.constructors.(0), [ y; x ]))
              | VRigid (a, [ EProj (0, p) ]), VRigid (b, [ EProj (1, q) ])
                when a = b && p = first && q = second ->
                  assign st level meta args (VRigid (a, []))
              | _ -> false)
          | _ -> false
        in
        List.exists
          (fun (p : postponed) ->
            tick st;
            p.level = level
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
           (constructor_info st constructor).fields
         <> 0
    then false
    else
      match field_variables fields with
      | None -> false
      | Some variables -> (
          match invert st args with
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
                (rename st meta width level (remove_fields map) value))
  in
  (* Both projections can supply a pair under an applied head, as in
     [?D Γ (fst t) (snd t) k = Σ (C t) (Q t k)]. Include trailing
     variables in the inverse, even when they follow the two projections. *)
  let rec reconstruct_pair level meta spine value = function
    | EApp (VRigid (a, [ EProj (i, p) ]))
      :: EApp (VRigid (b, [ EProj (j, q) ]))
      :: _
      when a = b
           &&
           match value with
           | VRigid (source, []) -> source = a
           | VRigid (_, EApp _ :: _) -> true
           | VCon (outer, [ VRigid (source, []) ]) ->
               source = a && (constructor_info st outer).fields = 1
           | VBlocked (_, EProj _ :: _, _) -> true
           | VDef (id, _) -> id <> erased
           | _ -> false ->
        let expand fst snd =
          match eta_pair fst with
          | Some info when info.projections.(1) = snd -> (
              match invert st spine with
              | Some (arity, map) ->
                  let body =
                    rename_pair st meta arity level map ~source:a
                      ~constructor:info.constructors.(0) value
                  in
                  install st meta arity body
              | None -> false)
          | _ -> false
        in
        if i = 1 && j = 0 then expand q p else i = 0 && j = 1 && expand p q
    | EApp (VRigid (_, [])) :: rest
      when match value with
           | VDef _ | VRigid (_, EApp _ :: _) -> true
           | _ -> false ->
        tick st;
        reconstruct_pair level meta spine value rest
    | _ -> false
  in
  let candidate level meta spine value =
    if st.metas.(meta).kept || st.metas.(meta).frozen then false
    else
      match (spine, value) with
      | EProj (0, first) :: args, (VRigid (_, ([] | [ EProj (0, _) ])) as x) ->
          complete_pair level meta args first x
      | _ when reconstruct_pair level meta spine value spine -> true
      | EApp arg :: rest, (VDef _ | VCon _ | VBlocked _ | VRigid _ | VPi _)
        when prune_nested level meta arg rest value ->
          true
      | _, VRigid (source, (_ :: _ as elims)) -> (
          (match elims with
          | EApp _ :: _ ->
              restrict_datatype_arguments ~projection st level meta spine value
          | _ -> false)
          || prune_field level meta spine source value
          ||
          match elims with
          | [ EProj (field, id) ] -> project_input meta spine source field id
          | _ -> false)
      | EApp argument :: rest, (VDef _ | VPi _ | VRigid (_, [])) -> (
          match (force st argument, value) with
          (* A single-field eta projection can supply its whole record. *)
          | (VRigid (source, [ EProj (0, id) ]) as field), VRigid (variable, [])
            when source = variable -> (
              match projection id with
              | Some (data, 0) when eta_record st data ->
                  let info = datatype_info st data in
                  info.defined
                  && Array.length info.projections = 1
                  && info.projections.(0) = id
                  && (not (irrelevant_field info 0))
                  && assign st level meta spine
                       (VCon (info.constructors.(0), [ field ]))
              | _ -> false)
          | VCon (constructor, fields), result
            when match result with
                 | VRigid (_, []) -> true
                 | VDef (data, _) when data <> erased -> (
                     match (global st data).definition with
                     | Datatype _ -> true
                     | _ -> false)
                 | _ -> false ->
              independent level meta value ~extra:1 constructor fields rest
          | VRigid (last, []), VRigid (source, []) when last <> source -> (
              match rest with
              | EApp record :: args -> (
                  match force st record with
                  | VCon (constructor, (_ :: _ as fields)) ->
                      independent level meta value ~extra:2 constructor fields
                        args
                  | _ -> false)
              | _ -> false)
          | VRigid (source, [ EProj (field, _) ]), VPi _
            when field < 4096
                 && List.exists
                      (function
                        | EApp (VRigid (whole, [])) -> whole = source
                        | _ -> false)
                      rest -> (
              (* Prefer the explicit field argument when the result can be
                 renamed without referring to the whole record. *)
              match invert st rest with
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
                      ((projected_key source field, arity) :: remove_record map)
                  in
                  install st meta (arity + 1)
                    (rename st meta (arity + 1) level map value))
          | _ -> false)
      | _ -> false
  in
  let rec search = function
    | [] -> false
    | equation :: rest when waits_on_guard st equation ->
        tick st;
        search rest
    | equation :: rest ->
        tick st;
        let depth = st.depth in
        let solved =
          try
            match (force st equation.left, force st equation.right) with
            | VFlex (meta, left), VFlex (other, right) when meta = other ->
                intersect meta left right
            | VFlex (meta, spine), value | value, VFlex (meta, spine) ->
                candidate equation.level meta spine value
            | _ -> false
          with Exit | Mismatch ->
            st.depth <- depth;
            false
        in
        solved || search rest
  in
  search st.postponed [@nontail]

let level_leq st level left right =
  convertible st level (level_maximum st left right) right

(* Upstream's [leqSort]. The strict universes are above the fibrant ones
   at the same level, and [IUniv] is below the strict universes only.
   [Prop ℓ ≤ Set ℓ] and [Propω ≤ Setω], but no Set is below [Propω]. *)
let sort_leq st level left right =
  match (left, right) with
  | (VUniverse left | VProposition left), VUniverse right ->
      level_leq st level left right
  | VProposition left, VProposition right -> level_leq st level left right
  | (VUniverse left | VProposition left | VStrict left), VStrict right ->
      level_leq st level left right
  | (VOmega left | VProposition_omega left), VOmega right
  | VProposition_omega left, VProposition_omega right ->
      left <= right
  | ( (VOmega left | VStrict_omega left | VProposition_omega left),
      VStrict_omega right ) ->
      left <= right
  | (VUniverse _ | VProposition _), VOmega _
  | VProposition _, VProposition_omega _ ->
      true
  | (VUniverse _ | VProposition _ | VStrict _), VStrict_omega _ -> true
  | VInterval_universe, (VInterval_universe | VStrict _ | VStrict_omega _) ->
      true
  | VLevel_universe, VLevel_universe -> true
  (* [SizeUniv] is related to no other sort. *)
  | VSize_universe, VSize_universe -> true
  | _ -> false

let[@zero_alloc strict] outer_level_atom level (value @ local) =
  match value with
  | VRigid (slot, []) -> slot < level
  | VFlex (_, []) -> true
  | _ -> false

let[@zero_alloc strict] rec outer_level_atoms level (atoms @ local) =
  match atoms with
  | [] -> true
  | (atom, _) :: rest ->
      outer_level_atom level atom && outer_level_atoms level rest

let eval_strengthened st level term =
  let rec environment count =
    if count < 0 then [] else VRigid (count, []) :: environment (count - 1)
  in
  eval st (zero_level :: environment (level - 1)) term

let strengthen_level st level value =
  eval_strengthened st level (quote st (level + 1) value)

let strengthen_codomain_level st level value =
  let value = force st value in
  let independent =
    match value with
    | VLevel (_, atoms) -> outer_level_atoms level atoms
    | atom -> outer_level_atom level atom
  in
  (* Absolute levels of bare outer variables survive removing the
     innermost binder. Their maximum already belongs to the outer scope. *)
  if independent then Some value
  else
    let term = quote st (level + 1) value in
    if free_in 0 term then None else Some (eval_strengthened st level term)

(* The sort of a function type whose codomain sort lives under the bound
   variable. A codomain level that depends on that variable has no finite
   level, so the function type lives in Setω, or Propω for a family of
   propositions. As upstream's [funUniv], the kind is the codomain's. *)
let rec pi_sort st level domain codomain =
  let strict = function VStrict _ | VStrict_omega _ -> true | _ -> false in
  let omega = function
    | VOmega index | VStrict_omega index | VProposition_omega index -> index
    | _ -> 0
  in
  (* As [funUniv], a function type has the kind of its codomain's sort
     unless either side is strict. *)
  let omega_sort index =
    if strict domain || strict codomain then VStrict_omega index
    else
      match codomain with
      | VProposition _ | VProposition_omega _ -> VProposition_omega index
      | _ -> VOmega index
  in
  match (domain, codomain) with
  (* A function from sizes has the sort of its codomain, and a function
     from a small sort into sizes is a size function. *)
  | VSize_universe, (VUniverse _ | VProposition _ | VStrict _) ->
      pi_sort st level (VUniverse zero_level) codomain
  | VSize_universe, codomain -> codomain
  | ( ( VUniverse _ | VProposition _ | VStrict _ | VInterval_universe
      | VLevel_universe ),
      VSize_universe ) ->
      VSize_universe
  | ( (VOmega index | VStrict_omega index | VProposition_omega index),
      VSize_universe ) ->
      omega_sort index
  (* Upstream's [funSort]: [IUniv] behaves like [SSet], except that
     functions from the interval into a universe stay in that universe. *)
  | VInterval_universe, VInterval_universe -> VStrict zero_level
  | VInterval_universe, (VUniverse right | VProposition right | VStrict right)
    -> (
      match strengthen_codomain_level st level right with
      | Some right -> (
          match codomain with
          | VUniverse _ -> VUniverse right
          | VProposition _ -> VProposition right
          | _ -> VStrict right)
      | None -> VStrict_omega 0)
  | ( VInterval_universe,
      (VOmega index | VStrict_omega index | VProposition_omega index) )
  | ( (VOmega index | VStrict_omega index | VProposition_omega index),
      VInterval_universe ) ->
      VStrict_omega index
  | (VUniverse left | VProposition left | VStrict left), VInterval_universe ->
      VStrict left
  | (VOmega _ | VStrict_omega _ | VProposition_omega _), _
  | _, (VOmega _ | VStrict_omega _ | VProposition_omega _) ->
      omega_sort (max (omega domain) (omega codomain))
  (* Among small sorts, only LevelUniv can quantify into LevelUniv.
     Quantifying over LevelUniv into an ordinary universe yields an omega. *)
  | VLevel_universe, VLevel_universe -> VLevel_universe
  | _, VLevel_universe | VLevel_universe, VInterval_universe ->
      raise Invalid_function_sort
  | VLevel_universe, (VUniverse _ | VProposition _ | VStrict _) -> omega_sort 0
  | ( (VUniverse left | VProposition left | VStrict left),
      (VUniverse right | VProposition right | VStrict right) ) -> (
      match strengthen_codomain_level st level right with
      | Some right -> (
          let level = level_maximum st left right in
          if strict domain || strict codomain then VStrict level
          else
            match codomain with
            | VProposition _ -> VProposition level
            | _ -> VUniverse level)
      | None -> omega_sort 0)

let successor_sort st = function
  | VUniverse level | VProposition level -> VUniverse (level_successor st level)
  | VOmega level | VProposition_omega level -> VOmega (level + 1)
  | VStrict level -> VStrict (level_successor st level)
  | VStrict_omega level -> VStrict_omega (level + 1)
  | VInterval_universe -> VStrict (VLevel (1, []))
  | VLevel_universe -> VUniverse (VLevel (1, []))
  | VSize_universe -> VOmega 0
