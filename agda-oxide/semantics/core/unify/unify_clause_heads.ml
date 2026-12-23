include Unify_result_heads

(* Upstream [Agda.TypeChecking.Injectivity]. A clause's result head, and the
   clauses of a function grouped by it, let an equation [f us = v] with [f us]
   blocked on a metavariable pick the only clause that can produce the head of
   [v]. *)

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

(* A variable that the indices of a constructor fix is a dot pattern, as
   upstream's [DotP]. Return the cells to clear after the branch. *)
let force_indices st slots refinements =
  List.filter_map
    (fun (index, term) ->
      Term.tick st;
      match List.nth_opt slots index with
      | Some (Argument (_, cell) | Field cell)
        when (match !cell with Hole -> true | _ -> false)
             && not (mentions_cell cell slots term) ->
          cell := Forced (term, slots);
          Some cell
      | _ -> None)
    refinements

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
                        let forced =
                          match index_refinements with
                          | None -> []
                          | Some refinements ->
                              force_indices st slots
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

(* The argument that makes a function projection-like. *)
module Principal = struct
  (* Whether a type is a datatype or axiom applied to the [count] preceding
     parameters in order. *)
  let rec applied st count index = function
    | Term.App (fn, Term.Var i) when i = index && index < count ->
        Term.tick st;
        applied st count (index + 1) fn
    | Term.Def head when index = count && head >= 0 -> (
        match (Term.global st head).Term.definition with
        | Term.Datatype _ | Term.Axiom -> true
        | _ -> false)
    | _ -> false

  (* Whether a term under [depth] binders uses neither the [count] parameters
     nor the function [id] itself. *)
  let rec independent st id count depth term =
    Term.tick st;
    match term with
    | Term.Var index -> index < depth - count || index >= depth
    | Term.Def head -> head <> id
    | Term.App (fn, arg) ->
        independent st id count depth fn && independent st id count depth arg
    | Term.Proj (record, _, _) -> independent st id count depth record
    | Term.Lam (_, body) -> independent st id count (depth + 1) body
    | Term.Pi (_, domain, body) ->
        independent st id count depth domain
        && independent st id count (depth + 1) body
    | Term.Sort (Term.Universe l | Term.Strict l | Term.Proposition l) ->
        independent st id count depth l
    | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> true

  (* Whether a clause tree matches at most once, on the argument after the
     [count] parameters, and its bodies are independent of them. *)
  let rec shallow st id count depth matched tree =
    Term.tick st;
    match tree with
    | Term.Bind rest -> shallow st id count (depth + 1) matched rest
    | Term.Bound (value, rest) ->
        independent st id count depth value
        && shallow st id count (depth + 1) matched rest
    | Term.Split { slot; branches; _ } when (not matched) && slot = count ->
        Iarray.for_all
          (function
            | None -> true
            | Some (fields, branch) ->
                shallow st id count (depth + fields) true branch)
          branches
    | Term.Split_literal { slot; cases; fallback }
      when (not matched) && slot = count ->
        shallow st id count depth true fallback
        && Iarray.for_all
             (fun (_, branch) -> shallow st id count depth true branch)
             cases
    | Term.Body term -> depth >= count && independent st id count depth term
    | Term.Split _ | Term.Split_literal _ | Term.Copattern _ | Term.Unreachable
      ->
        false

  (* As in Agda, prefer the last eligible principal argument. *)
  let rec last st id tree count found = function
    | Term.Pi (_, domain, body) ->
        Term.tick st;
        let found =
          if
            count > 0 && applied st count 0 domain
            && shallow st id count 0 false tree
          then Some count
          else found
        in
        last st id tree (count + 1) found body
    | _ -> found
end

(* A lossy comparison must not infer the parameters Agda drops from a
   projection-like function. Mirror [makeProjection] on the checked tree:
   a principal argument [D x₁ ... xₙ] determines the preceding parameters,
   and only that argument can be matched, once. *)
let projection_position st id =
  match Term.global st id with
  | { Term.projection_status = Term.Projection_at position; _ } -> Some position
  | {
   Term.projection_status = Term.Projection_candidate;
   Term.sealed = false;
   Term.definition = Term.Function { Term.tree = Some tree; _ };
   Term.type_;
   _;
  } -> (
      match Principal.last st id tree 0 None type_ with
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
