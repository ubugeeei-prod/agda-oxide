module Variance = Unify_variance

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

(* A neutral call cannot reduce to a constructor. For an eta record,
   check that comparison actually observes a data field before using
   the saturated calls to infer their arguments. *)
let observable_pair st id count clauses other =
  let applied head spine =
    Unify_spines.applied_type st (Term.global st head) spine
  in
  match Eval.force st other with
  | Term.VBlocked (head, args, blocker)
    when head = id && blocker = Term.rigid
         && st.Term.operand_capture = None
         && (not (Eval.rewriting_active st))
         && (not (Term.global st id).sealed)
         && List.compare_length_with args count = 0 -> (
      try
        match applied id args with
        | Term.VDef (data, params) when data >= 0 && Term.eta_record st data
          -> (
            let info = Term.datatype_info st data in
            info.defined
            && (not (Term.global st data).sealed)
            && Array.length info.constructors = 1
            && Array.length info.projections = 2
            && (not (Term.irrelevant_field info 0))
            &&
            let c = info.constructors.(0) in
            (not (Term.global st c).sealed)
            && List.for_all
                 (fun (_, clause) ->
                   Term.tick st;
                   clause.arity = count && clause.result = Head_constant c)
                 clauses
            &&
            match applied c params with
            | Term.VPi (binder, domain, _) when not binder.irrelevant -> (
                match Eval.force st domain with
                | Term.VDef (field, _) when field >= 0 -> (
                    match Term.global st field with
                    | { Term.sealed = false; definition = Term.Datatype d; _ }
                      ->
                        d.defined && (not d.record)
                        && Array.length d.constructors > 1
                    | _ -> false)
                | _ -> false)
            | _ -> false)
        | _ -> false
      with Term.Mismatch -> false)
  | _ -> false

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
   a fixed datatype or pair head. Field aliases do not consume arguments. *)
let eta_result_head st id tree arguments =
  (* Notation such as [pair = Σ] can introduce a plain alias. Only a
     fixed datatype head survives, never a variable or another split. *)
  let datatype_head term =
    match Variance.application_head term with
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
        | Term.Con c, [ _; _ ]
          when (not (Term.global st c).sealed)
               && Term.eta_record st (Term.constructor_info st c).datatype ->
            Head_constant c
        | Term.Def head, args when head <> Term.erased -> (
            match Term.global st head with
            | { Term.definition = Term.Datatype _; _ } -> Head_constant head
            | {
             Term.sealed = false;
             Term.definition =
               Term.Function { Term.tree = Some alias; Term.builtin = None; _ };
             _;
            } -> (
                match Variance.alias_body 0 alias with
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
          match Variance.alias_body 0 tree with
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
                    match Variance.application_head argument with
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

(* A numeral conversion has three parameters, a literal and evidence.
   Only a projection-like converter can expose the literal here. *)
let projects_numeral st prefix =
  match Term.spine4 prefix with
  | Term.Applied4
      (Term.Def converter, _, _, _, Term.Lit (Term.Nat _ | Term.Wide_nat _)) ->
      converter <> Term.erased
      && st.Term.operand_capture = None
      && (not (Eval.rewriting_active st))
      && numeral_projection st converter
  | _ -> false

(* A projected method such as dependent pair notation can hide a
   datatype. Follow at most one public alias and a short telescope. *)
let projects_method st body =
  let rec head = function
    | Term.App (fn, _) ->
        Term.tick st;
        head fn
    | term -> term
  in
  let rec projects depth aliases = function
    | Term.Bind rest when depth > 0 ->
        Term.tick st;
        projects (depth - 1) aliases rest
    | Term.Body (Term.Proj (Term.Var _, _, _)) -> true
    | Term.Body term when aliases > 0 -> (
        match head term with
        | Term.Def id -> method_head depth (aliases - 1) id
        | _ -> false)
    | _ -> false
  and method_head depth aliases id =
    id >= 0
    &&
    match Term.global st id with
    | {
     Term.sealed = false;
     definition = Term.Function { tree = Some tree; builtin = None; _ };
     _;
    } ->
        projects depth aliases tree
    | _ -> false
  in
  st.Term.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match head body with
  | Term.Def id -> method_head 16 1 id
  | Term.Proj _ -> true
  | _ -> false

let clause_head st slots body =
  match (body_head st slots body [], body) with
  | Head_unknown, Term.App (prefix, _)
    when projects_numeral st prefix || projects_method st body -> (
      let env =
        List.mapi
          (fun index _ ->
            Term.tick st;
            { Term.operand_raw = Term.VRigid (index, []) })
          slots
      in
      match Eval.force st (Eval.eval st env body) with
      | Term.VLit lit when projects_numeral st prefix -> literal_head st lit
      | Term.VCon (constructor, _) when projects_numeral st prefix ->
          Head_constant constructor
      | Term.VDef (id, _) when id >= 0 && not (Term.global st id).Term.sealed
        -> (
          match (Term.global st id).Term.definition with
          | Term.Datatype _ -> Head_constant id
          | _ -> Head_unknown)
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

(* A projection can expose a blocked family application while a binder
   keeps the same call around its blocked image. Only a rigid application
   can guide inference for the other call's unresolved index. *)
let same_family st id blocker = function
  | Term.VBlocked (head, Term.EApp _ :: _, meta)
    when blocker = Term.rigid && meta >= 0 && head = id && id >= 0
         && st.Term.call_inference = Term.Lossy
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match (Term.global st id).Term.definition with
      | Term.Function { tree = Some _; _ } -> true
      | _ -> false)
  | _ -> false

(* Projection forgets the retained call but preserves a stuck function
   and its eliminations. Only try lossy inference on the same field when
   at least one call waits on a metavariable. *)
let infer_call st id left right =
  match (left, right) with
  | Term.VCall _, Term.VCall _ -> Term.infer_arguments st.Term.call_inference id
  | Term.VBlocked (_, Term.EApp _ :: _, blocker), Term.VCall (_, _, image)
  | Term.VCall (_, _, image), Term.VBlocked (_, Term.EApp _ :: _, blocker) ->
      same_family st id blocker image
  | ( Term.VBlocked (_, Term.EProj (i, _) :: _, x),
      Term.VBlocked (_, Term.EProj (j, _) :: _, y) )
    when i = j && id >= 0
         && st.call_inference = Term.Lossy
         && (x >= 0 || y >= 0)
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match (Term.global st id).Term.definition with
      | Term.Function { tree = Some _; _ } -> true
      | _ -> false)
  | _ -> false

(* A field projected before its record was solved still carries the
   projection's name. Expose the solved field once, without forcing away
   the call whose arguments can determine a blocked index. *)
let projected_call st id blocker field original =
  match field with
  | Term.VFlex (meta, Term.EProj _ :: _)
    when blocker >= 0
         && st.Term.call_inference = Term.Lossy
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && Term.meta_solved st meta -> (
      match Eval.expose_solution st field with
      | Term.VCall (head, _, _) as call when head = id -> call
      | _ -> original)
  | _ -> original

(* In lossy mode either wrapper can retain its own name after reducing
   to the same blocked function as the other call. Expose that common head
   only for a trial against a rigid application. The caller retains
   both original calls for fallback. *)
let aligned_calls st left right =
  match (left, right) with
  | ( Term.VCall (f, _, Term.VBlocked (id, Term.EApp _ :: _, blocker)),
      Term.VCall (g, _, (Term.VFlex _ as field)) )
    when f <> g && f = id ->
      #(left, projected_call st id blocker field right)
  | ( Term.VCall (g, _, (Term.VFlex _ as field)),
      Term.VCall (f, _, Term.VBlocked (id, Term.EApp _ :: _, blocker)) )
    when f <> g && f = id ->
      #(projected_call st id blocker field left, right)
  | ( Term.VCall (f, _, (Term.VBlocked (id, Term.EApp _ :: _, x) as a)),
      Term.VCall (g, _, (Term.VBlocked (other, Term.EApp _ :: _, y) as b)) )
    when id = other && id >= 0
         && ((x >= 0 && y = Term.rigid) || (x = Term.rigid && y >= 0))
         && st.Term.call_inference = Term.Lossy
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         (* The same field can select the same blocked function on both
            sides. Compare its applications, never the record receivers. *)
         && (f <> g
            || f >= 0 && f <> id && st.faces.path < 0
               &&
               match (Term.global st f).projection_status with
               | Term.Projection_at _ -> true
               | _ -> false) -> (
      match (Term.global st id).Term.definition with
      | Term.Function { tree = Some _; _ } -> #(a, b)
      | _ -> #(left, right))
  | _ -> #(left, right)
