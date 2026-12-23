module Compare = Termination_compare
module Group = Termination_group
module Shape = Termination_shape
module Terms = Termination_terms

type t = {
  state : Session.state;
  group : Group.t;
  matrix : Compare.matrix;
  shapes : Shape.t;
}

(* A field that a call projects, and the call's own clause: the caller's
   parameter patterns and the number of variables there. *)
type projected = {
  field : int * int;
  parameters : Term.value list Lazy.t;
  size : int;
}

let create state group matrix shapes = { state; group; matrix; shapes }

(* How many parameters a function of the group binds first. *)
let bind_count t id =
  let rec count = function Term.Bind rest -> 1 + count rest | _ -> 0 in
  List.fold_left
    (fun found (other, _, _, tree) -> if other = id then count tree else found)
    0 t.group.functions

let is_variable = function Term.Var _ -> true | _ -> false

(* Only a variable or a constructor applied to variables gives the selected
   branch its original structural arguments without unfolding a call. *)
let is_structural core term =
  Term.tick core;
  match Term.spine_view [] term with
  | Term.Var _, [] -> true
  | Term.Con _, fields -> List.for_all is_variable fields
  | _ -> false

(* An argument that a reduced call leaves to inspect. It keeps the guardedness
   of the call only where it is the whole right side. *)
type kept = { argument : Term.term; is_right_side : bool }

(* A clause being selected by the arguments of a call. *)
type selection = {
  (* The [count] matched values, newest first. *)
  values : Term.value Lazy.t list;
  count : int;
  (* The argument each value was taken from. *)
  sources : Term.term option list;
  (* The local definitions on the path, newest first, each after the number of
     variables in its scope. *)
  bound : (int * Term.term) list;
  (* The arguments not matched yet. *)
  arguments : Term.term list;
}

let bind selection value source =
  {
    selection with
    values = value :: selection.values;
    count = selection.count + 1;
    sources = source :: selection.sources;
  }

(* The local definitions that the right side [term] uses. A local definition
   uses the variables it mentions only where the right side, or a later
   definition it uses, uses it. The variable of one bound with [scope]
   variables in scope has index [count - 1 - scope] under [count]. *)
let used_definitions { bound; count; _ } term =
  let uses scope (count, term) = Term.free_in (count - 1 - scope) term in
  List.fold_left
    (fun used ((scope, _) as definition) ->
      if uses scope (count, term) || List.exists (uses scope) used then
        definition :: used
      else used)
    [] bound

(* The arguments that the right side [term] of the selected clause uses. *)
let kept_arguments ({ count; sources; arguments; _ } as selection) term =
  let definitions = used_definitions selection term in
  let is_used index =
    Term.free_in index term
    || List.exists
         (fun (scope, definition) ->
           index >= count - scope
           && Term.free_in (index - (count - scope)) definition)
         definitions
  in
  let is_index index =
    match term with Term.Var other -> other = index | _ -> false
  in
  let keep (index, kept) source =
    let is_kept argument =
      List.exists (fun other -> other.argument == argument) kept
    in
    let kept =
      match source with
      | Some argument when is_used index && not (is_kept argument) ->
          { argument; is_right_side = is_index index } :: kept
      | _ -> kept
    in
    (index + 1, kept)
  in
  let _, kept = List.fold_left keep (0, []) sources in
  let unmatched argument = { argument; is_right_side = false } in
  kept @ List.map unmatched arguments

(* The function of the projected field, when [term] is a call to a definition
   by copatterns that the remaining arguments saturate. A mixed branch
   captures variables and may leave trailing arguments for the helper. *)
let projected_function t { field = record, index; _ } selection term =
  match Term.spine_view [] term with
  | Term.Def helper, captured when List.for_all is_variable captured -> (
      match Hashtbl.find_opt t.group.copatterns helper with
      | Some (data, fields)
        when data = record && index >= 0
             && index < Iarray.length fields
             && bind_count t helper
                = List.length captured + List.length selection.arguments ->
          Some (Iarray.get fields index, captured)
      | _ -> None)
  | _ -> None

(* A call that only selects a field of the copattern definition in the
   selected clause. The projection goes away when that field's component is
   confirmed. Within the caller's component, the edge to the field's function
   is recorded instead. The caller still visits every argument, including
   endpoints. *)
let reduces_projection t projected selection ~caller ~env ~inputs term =
  let core = t.state.core and group = t.group in
  match projected_function t projected selection term with
  | None -> false
  | Some (target, captured) -> (
      match Hashtbl.find_opt group.components.component target with
      | None -> false
      | Some root when Group.is_confirmed group root -> true
      | Some _ ->
          Group.same_component group target caller
          && selection.arguments <> [] && target <> caller
          && (not (Hashtbl.mem group.copatterns target))
          && List.for_all (is_structural core) inputs
          && List.for_all
               (fun (_, term) -> is_structural core term)
               selection.bound
          &&
          let captured_value = function
            | Term.Var index -> Lazy.force (List.nth selection.values index)
            | _ -> t.matrix.opaque
          in
          t.matrix.record
            ~corner:(Group.corner group ~guarded:false caller 0)
            caller
            (Lazy.force projected.parameters)
            projected.size target
            (List.map captured_value captured
            @ List.map (Shape.shape t.shapes env) selection.arguments);
          true)

(* The branch of a split that [value] selects, with the values of its
   fields. *)
let selected_branch t ~root data value =
  let e = t.state in
  let core = e.core in
  let ordinal constructor =
    (Term.constructor_info core constructor).Term.ordinal
  in
  match value with
  | Term.VCon (constructor, fields) -> Some (ordinal constructor, fields)
  | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ->
      if Term.natural_zero number then
        Option.map (fun zero -> (ordinal zero, [])) (Session.builtin e "ZERO")
      else
        Option.map
          (fun successor ->
            let operand_raw = Term.VLit (Term.natural_pred number) in
            (ordinal successor, [ { Term.operand_raw } ]))
          (Session.builtin e "SUC")
  | Term.VRigid _ | Term.VDef _ | Term.VBlocked _ ->
      (* The hidden tree of a recursive call blocks reduction, but an eta
         record still splits into projections. *)
      let is_neutral =
        match value with
        | Term.VBlocked (id, _, blocker) ->
            blocker = Term.undefined id
            && Hashtbl.find_opt t.group.components.component id = Some root
        | _ -> true
      in
      if Term.eta_record core data && is_neutral then
        let info = Term.datatype_info core data in
        Some (0, Terms.projected_fields core info value)
      else None
  | _ -> None

(* Agda's [tryReduceNonRecursiveClause]: a call to a function of the caller's
   strongly connected component is replaced by the right side of the clause
   its arguments select, when that clause mentions no function of the
   component. The call then disappears, and the calls in an argument remain
   only where the right side uses that argument. *)
let reduce_away ?projected t caller callee env inputs : kept list option =
  let core = t.state.core and group = t.group in
  let is_recursive = Group.is_recursive group callee in
  let rec select ~root selection tree =
    Term.tick core;
    let { values; count; _ } = selection in
    match (tree, selection.arguments) with
    | Term.Bind _, [] -> None
    | Term.Bind rest, argument :: arguments ->
        let value =
          lazy
            (Group.with_confirmed group (fun () ->
                 Eval.force core (Eval.eval core env argument)))
        in
        let selection = { selection with arguments } in
        select ~root (bind selection value (Some argument)) rest
    | Term.Bound (term, _), _ when is_recursive count term -> None
    | Term.Bound (term, rest), _ ->
        (* A local definition uses the arguments it mentions, which
           [kept_arguments] finds through [bound]. *)
        let value =
          lazy
            (Eval.eval core
               (List.map
                  (fun value -> { Term.operand_raw = Lazy.force value })
                  values)
               term)
        in
        let selection =
          { selection with bound = (count, term) :: selection.bound }
        in
        select ~root (bind selection value None) rest
    | Term.Body term, _ -> (
        match projected with
        | Some projected ->
            if
              reduces_projection t projected selection ~caller ~env ~inputs term
            then Some []
            else None
        | None when is_recursive count term -> None
        | None -> Some (kept_arguments selection term))
    | (Term.Unreachable | Term.Copattern _), _ -> None
    | Term.Split_literal { slot; cases; fallback }, _ -> (
        match Lazy.force (List.nth values (count - 1 - slot)) with
        | Term.VLit literal ->
            select ~root selection
              (Eval.literal_branch core cases fallback literal 0
                 (Iarray.length cases))
        | _ -> None)
    | Term.Split { slot; data; branches; _ }, _ -> (
        let position = count - 1 - slot in
        let value = Lazy.force (List.nth values position) in
        match selected_branch t ~root data value with
        | None -> None
        | Some (ordinal, fields) -> (
            match Iarray.get branches ordinal with
            | Some (arity, subtree) when List.length fields = arity ->
                (* The original argument is the source of each field used by
                   the selected clause. *)
                let source = List.nth selection.sources position in
                select ~root
                  {
                    selection with
                    values = Terms.lazy_fields core fields @ values;
                    count = count + arity;
                    sources =
                      List.map (fun _ -> source) fields @ selection.sources;
                  }
                  subtree
            | _ -> None))
  in
  match
    ( List.find_opt (fun (other, _, _, _) -> other = callee) group.functions,
      Hashtbl.find_opt group.components.component caller )
  with
  | Some (_, _, _, tree), Some root
    when Group.same_component group callee caller ->
      select ~root
        { values = []; count = 0; sources = []; bound = []; arguments = inputs }
        tree
  | _ -> None

(* For an implicit path endpoint, follow a single constructor split directly
   to its generated with-function, and answer the arguments of the original
   call for the ordinary walk. Only variables passed unchanged to the helper
   can witness structural descent. *)
let forward t caller parameters env size term =
  let e = t.state and group = t.group in
  let record_helper callee bindings body =
    match Term.spine_view [] body with
    | Term.Def helper, arguments
      when Group.same_component group helper caller
           && not
                (List.exists
                   (Group.is_recursive group callee (List.length bindings))
                   arguments) ->
        let passed = function
          | Term.Var index -> Shape.shape t.shapes env (List.nth bindings index)
          | _ -> t.matrix.opaque
        in
        t.matrix.record
          ~corner:(Group.corner group ~guarded:false caller 0)
          caller (Lazy.force parameters) size helper
          (List.map passed arguments);
        true
    | _ -> false
  in
  let rec follow callee bindings count arguments tree =
    Term.tick e.core;
    match (tree, arguments) with
    | Term.Bind rest, argument :: arguments ->
        follow callee (argument :: bindings) (count + 1) arguments rest
    | Term.Split { slot; data; branches; index_refinements = None }, []
      when slot = count - 1 && Session.Ids.mem e.session.higher_inductive data
      -> (
        match
          Session.point_with e callee data (Iarray.get branches) bindings
        with
        | Some (bindings, term) -> record_helper callee bindings term
        | None -> false)
    | _ -> false
  in
  match Term.spine_view [] term with
  | Term.Def callee, arguments when Group.same_component group callee caller
    -> (
      match
        List.find_opt (fun (id, _, _, _) -> id = callee) group.functions
      with
      | Some (_, _, _, tree) when follow callee [] 0 arguments tree ->
          Some arguments
      | _ -> None)
  | _ -> None
