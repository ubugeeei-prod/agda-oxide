type t = {
  guarding : int -> int -> bool;
  view : Core.term -> Core.term * Termination_group.elimination list;
  found_instances : Core.term -> Core.term;
  bind_count : int -> int;
  path_call :
    Core.term ->
    Termination_group.elimination list ->
    (Core.term * Core.term * Core.term * Core.term) list ->
    Core.term
    * Termination_group.elimination list
    * (Core.term * Core.term * Core.term * Core.term) list;
  field_call : Core.term -> Termination_group.field_call;
  reduce_away :
    ?field:(int * int) * Core.value list Lazy.t * int ->
    int ->
    int ->
    Core.operand list ->
    Core.term list ->
    (Core.term * bool) list option;
  forward :
    int ->
    Core.value list Lazy.t ->
    Core.operand list ->
    int ->
    Core.term ->
    Core.term list option;
}

let create e (group : Termination_group.t) matrix shapes =
  let core = e.Session.core in
  let group_member = Termination_terms.group_member in
  let coinductive_projection = Termination_group.coinductive_projection in
  let substitute = Termination_inline.substitute in
  let ( functions,
        component,
        confirmed,
        recursive,
        with_confirmed,
        copatterns,
        guarded_group,
        corner ) =
    Termination_group.
      ( group.functions,
        group.component,
        group.confirmed,
        group.recursive,
        group.with_confirmed,
        group.copatterns,
        group.guarded_group,
        group.corner )
  in
  let opaque, record = Termination_compare.(matrix.opaque, matrix.record) in
  let shape = shapes.Termination_shape.shape in
  let guarding = Hashtbl.create 4 in
  let guarding record field =
    match Hashtbl.find_opt guarding (record, field) with
    | Some answer -> answer
    | None ->
        let answer = coinductive_projection e record field in
        Hashtbl.replace guarding (record, field) answer;
        answer
  in
  (* The head of a term and its eliminations in order. A projection is an
     elimination of its record whether it is written as a projection or as
     the application of the projection function. *)
  let rec view term =
    let head, arguments = Core.spine_view [] term in
    let applied =
      List.map (fun argument -> Termination_group.Apply argument) arguments
    in
    match head with
    | Core.Proj (record, field, projection) ->
        let owner =
          match Session.Ids.find_opt e.session.fields projection with
          | Some (owner, _) -> owner
          | None -> -1
        in
        let head, eliminations = view record in
        ( head,
          eliminations @ (Termination_group.Project (owner, field) :: applied)
        )
    | Core.Def projection -> (
        (* What opening a record module makes of a field projects too, as
           [_==_ {{r}}] after [open Eq {{...}}] is Agda's [r .==]. A copy
           given a variable for the value no longer takes it. *)
        let site =
          if Session.Ids.mem e.session.bound_copies projection then None
          else Session.projection_site e projection
        in
        match site with
        | Some (origin, position) when List.length arguments > position -> (
            match Session.Ids.find_opt e.session.fields origin with
            | Some (owner, field) ->
                let receiver = List.nth arguments position in
                let rest = List.filteri (fun i _ -> i > position) arguments in
                let head, eliminations = view receiver in
                ( head,
                  eliminations
                  @ Termination_group.Project (owner, field)
                    :: List.map
                         (fun argument -> Termination_group.Apply argument)
                         rest )
            | None -> (head, applied))
        | _ -> (head, applied))
    | _ -> (head, applied)
  in
  (* An instance that search found stands in the clause as the term the
     search found, as in Agda's clause: the solution's value has already
     unfolded it, which would hide the call to the instance and its fields. *)
  let rec has_found = function
    | Core.Meta meta -> Session.Ids.mem e.session.instance_terms meta
    | Core.App (fn, argument) -> has_found fn || has_found argument
    | Core.Lam (_, body) | Core.Proj (body, _, _) -> has_found body
    | Core.Pi (_, domain, body) -> has_found domain || has_found body
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        has_found level
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        false
  in
  let rec found_instances fuel term =
    match term with
    | Core.Meta _ | Core.App _ -> (
        let head, arguments = Core.spine_view [] term in
        let arguments = List.map (found_instances fuel) arguments in
        let apply head =
          List.fold_left (fun fn argument -> Core.App (fn, argument)) head
        in
        match head with
        | Core.Meta meta when fuel > 0 -> (
            match Session.Ids.find_opt e.session.instance_terms meta with
            | Some (count, found) when List.length arguments >= count ->
                Core.tick core;
                let given = Array.of_list (Context.take count arguments) in
                apply
                  (found_instances (fuel - 1) (substitute count given found))
                  (Context.drop count arguments)
            | _ -> apply head arguments)
        | head -> apply (found_instances fuel head) arguments)
    | Core.Lam (binder, body) -> Core.Lam (binder, found_instances fuel body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi (binder, found_instances fuel domain, found_instances fuel body)
    | Core.Proj (record, field, projection) ->
        Core.Proj (found_instances fuel record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (found_instances fuel level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (found_instances fuel level))
    | Core.Sort (Core.Strict level) ->
        Core.Sort (Core.Strict (found_instances fuel level))
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
  in
  let found_instances term =
    if Session.Ids.length e.session.instance_terms = 0 || not (has_found term)
    then term
    else found_instances 64 term
  in
  (* A projection of a call to a definition by copatterns is a call to the
     function of that field, given the arguments before and after the
     projection, as Agda's clauses for the field eliminate both: the
     recursive [xs == ys] in [_==_ {{eqList}} (x ∷ xs) (y ∷ ys)] calls the
     field's function with [xs] and [ys]. Guarded groups keep counting the
     projections that guard a call. *)
  let rec through_fields callee arguments = function
    | Termination_group.Apply argument :: rest ->
        through_fields callee (argument :: arguments) rest
    | Termination_group.Project (_, field) :: rest as eliminations -> (
        match Hashtbl.find_opt copatterns callee with
        | Some (_, fields)
          when field < Iarray.length fields
               && Iarray.get fields field <> Core.erased ->
            through_fields (Iarray.get fields field) arguments rest
        | _ -> (callee, List.rev arguments, eliminations))
    | [] -> (callee, List.rev arguments, [])
  in
  let projected eliminations =
    List.exists
      (function
        | Termination_group.Project _ -> true
        | Termination_group.Apply _ -> false)
      eliminations
  in
  let rec path_call head eliminations extra =
    match (head, eliminations) with
    | ( Core.Def id,
        Termination_group.Apply level
        :: Termination_group.Apply family
        :: Termination_group.Apply left
        :: Termination_group.Apply right
        :: Termination_group.Apply path
        :: Termination_group.Apply point
        :: rest )
      when (Core.global core id).Core.definition
           = Core.Primitive Core.Path_apply ->
        (* An interval pattern occupies a column, followed by the
           arguments of the family. Also scan the four implicit terms
           for calls, outside the guarded position. *)
        Core.tick core;
        let head, prefix = view path in
        path_call head
          (prefix @ (Termination_group.Apply point :: rest))
          ((level, family, left, right) :: extra)
    | _ -> (head, eliminations, extra)
  in
  let projected_call head eliminations =
    match path_call head eliminations [] with
    | Core.Def callee, eliminations, extra when group_member callee functions ->
        let target, arguments, rest = through_fields callee [] eliminations in
        if
          (target <> callee || (extra <> [] && rest = []))
          && group_member target functions
        then Termination_group.Field (target, arguments, List.rev extra, rest)
        else Termination_group.Ordinary
    | _ -> Termination_group.Ordinary
  in
  let rec applies_path = function
    | Core.App (fn, _) -> applies_path fn
    | Core.Def id ->
        (Core.global core id).Core.definition = Core.Primitive Core.Path_apply
    | _ -> false
  in
  let field_call term =
    match term with
    | Core.App _
      when (not guarded_group) && core.faces.path >= 0 && applies_path term ->
        let head, eliminations = view term in
        projected_call head eliminations
    | (Core.App _ | Core.Proj _)
      when (not guarded_group) && Hashtbl.length copatterns > 0 ->
        let head, eliminations = view term in
        if projected eliminations then projected_call head eliminations
        else Termination_group.Ordinary
    | _ -> Termination_group.Ordinary
  in
  let bind_count id =
    let rec binds = function Core.Bind rest -> 1 + binds rest | _ -> 0 in
    List.fold_left
      (fun found (other, _, _, tree) ->
        if other = id then binds tree else found)
      0 functions
  in
  (* Only a variable or a constructor applied to variables gives the selected
     branch its original structural arguments without unfolding a call. *)
  let variable = function Core.Var _ -> true | _ -> false in
  let direct term =
    Core.tick core;
    match Core.spine_view [] term with
    | Core.Var _, [] -> true
    | Core.Con _, fields -> List.for_all variable fields
    | _ -> false
  in
  (* Agda's [tryReduceNonRecursiveClause]: a call to a function of the
     caller's strongly connected component is replaced by the right side of
     the clause its arguments select, when that clause mentions no function
     of the component. The call then disappears, and the calls in an
     argument remain only where the right side uses that argument. *)
  let reduce_away ?field caller callee env arguments =
    let inputs = arguments in
    match
      ( List.find_opt (fun (other, _, _, _) -> other = callee) functions,
        Hashtbl.find_opt component caller )
    with
    | Some (_, _, _, tree), Some root
      when Hashtbl.find_opt component callee = Some root ->
        let recursive = recursive callee in
        (* [values] are the matched values, newest first, [sources] the
           argument each was taken from, and [bound] the local definitions
           on the path with the number of variables in their scope. *)
        let rec select tree values count sources bound arguments =
          Core.tick core;
          match tree with
          | Core.Bind rest -> (
              match arguments with
              | argument :: remaining ->
                  select rest
                    (lazy
                       (with_confirmed (fun () ->
                            Core.force core (Core.eval core env argument)))
                    :: values)
                    (count + 1) (Some argument :: sources) bound remaining
              | [] -> None)
          | Core.Bound (term, rest) ->
              if recursive count term then None
              else
                (* A local definition uses the arguments it mentions, which
                   [used] finds through [bound]. *)
                select rest
                  (lazy
                     (Core.eval core
                        (List.map
                           (fun value ->
                             { Core.operand_raw = Lazy.force value })
                           values)
                        term)
                  :: values)
                  (count + 1) (None :: sources) ((count, term) :: bound)
                  arguments
          | Core.Body term when Option.is_some field -> (
              (* A mixed branch captures variables and may leave trailing
                 arguments for the helper. Require a saturated receiver. *)
              match (field, Core.spine_view [] term) with
              | Some ((owner, index), parameters, size), (Core.Def helper, args)
                when List.for_all variable args -> (
                  match Hashtbl.find_opt copatterns helper with
                  | Some (data, fields)
                    when data = owner && index >= 0
                         && index < Iarray.length fields
                         && bind_count helper
                            = List.length args + List.length arguments -> (
                      let target = Iarray.get fields index in
                      match Hashtbl.find_opt component target with
                      | Some id when Hashtbl.mem confirmed id -> Some []
                      | Some id
                        when id = root && arguments <> [] && target <> caller
                             && (not (Hashtbl.mem copatterns target))
                             && List.for_all direct inputs
                             && List.for_all
                                  (fun (_, term) -> direct term)
                                  bound ->
                          (* Keep the edge inside the component. The caller
                             still visits every argument, including endpoints. *)
                          let captured = function
                            | Core.Var i -> Lazy.force (List.nth values i)
                            | _ -> opaque
                          in
                          record
                            ~corner:(corner ~guarded:false caller 0)
                            caller (Lazy.force parameters) size target
                            (List.map captured args
                            @ List.map (shape env) arguments);
                          Some []
                      | _ -> None)
                  | _ -> None)
              | _ -> None)
          | Core.Body term ->
              if recursive count term then None
              else
                (* A local definition uses the variables it mentions only
                   where the right side, or a later definition it uses,
                   uses it. [bound] holds the newest first; the variable of
                   one bound with [scope] variables in scope has index
                   [count - 1 - scope] here. *)
                let needed =
                  List.fold_left
                    (fun needed (scope, other) ->
                      if
                        Core.free_in (count - 1 - scope) term
                        || List.exists
                             (fun (outer, body) ->
                               Core.free_in (outer - 1 - scope) body)
                             needed
                      then (scope, other) :: needed
                      else needed)
                    [] bound
                in
                let used index =
                  Core.free_in index term
                  || List.exists
                       (fun (scope, other) ->
                         index >= count - scope
                         && Core.free_in (index - (count - scope)) other)
                       needed
                in
                (* An argument that is the whole right side keeps the
                   guardedness of the call. *)
                let direct index =
                  match term with Core.Var other -> other = index | _ -> false
                in
                let _, found =
                  List.fold_left
                    (fun (index, found) source ->
                      ( index + 1,
                        match source with
                        | Some argument
                          when used index
                               && not
                                    (List.exists
                                       (fun (other, _) -> other == argument)
                                       found) ->
                            (argument, direct index) :: found
                        | _ -> found ))
                    (0, []) sources
                in
                Some
                  (found
                  @ List.map (fun argument -> (argument, false)) arguments)
          | Core.Unreachable | Core.Copattern _ -> None
          | Core.Split_literal { slot; cases; fallback } -> (
              match Lazy.force (List.nth values (count - 1 - slot)) with
              | Core.VLit literal ->
                  select
                    (Core.literal_branch core cases fallback literal 0
                       (Iarray.length cases))
                    values count sources bound arguments
              | _ -> None)
          | Core.Split { slot; data; branches; _ } -> (
              let scrutinee = Lazy.force (List.nth values (count - 1 - slot))
              and source = List.nth sources (count - 1 - slot) in
              let branch ordinal fields =
                match Iarray.get branches ordinal with
                | Some (fields_count, subtree)
                  when List.length fields = fields_count ->
                    select subtree
                      (Termination_terms.lazy_fields core fields @ values)
                      (count + fields_count)
                      (List.map (fun _ -> source) fields @ sources)
                      bound arguments
                | _ -> None
              in
              match scrutinee with
              | Core.VCon (constructor, fields) ->
                  branch (Core.constructor_info core constructor).Core.ordinal
                    fields
              | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number) -> (
                  match (Session.builtin e "ZERO", Session.builtin e "SUC") with
                  | Some zero, _ when Core.natural_zero number ->
                      branch (Core.constructor_info core zero).Core.ordinal []
                  | _, Some suc when not (Core.natural_zero number) ->
                      branch (Core.constructor_info core suc).Core.ordinal
                        [
                          {
                            Core.operand_raw =
                              Core.VLit (Core.natural_pred number);
                          };
                        ]
                  | _ -> None)
              | (Core.VRigid _ | Core.VDef _ | Core.VBlocked _)
                when Core.eta_record core data
                     &&
                     match scrutinee with
                     | Core.VBlocked (id, _, blocker) ->
                         blocker = Core.undefined id
                         && Hashtbl.find_opt component id = Some root
                     | _ -> true ->
                  (* The hidden tree of a recursive call blocks reduction,
                     but an eta record still splits into projections.
                     [branch] keeps the original call as the source of
                     each field used by the selected clause. *)
                  let info = Core.datatype_info core data in
                  let fields = ref [] in
                  Array.iteri
                    (fun field projection ->
                      fields :=
                        {
                          Core.operand_raw =
                            Core.project core scrutinee field projection;
                        }
                        :: !fields)
                    info.Core.projections;
                  branch 0 !fields
              | _ -> None)
        in
        select tree [] 0 [] [] arguments
    | _ -> None
  in
  (* For an implicit path endpoint, follow a single constructor split
     directly to its generated with-function. Keep the arguments of the
     original call visible to the ordinary walk. Only variables passed
     unchanged to the helper can witness structural descent. *)
  let forward caller parameters env size term =
    let follow callee bindings count body =
      match Core.spine_view [] body with
      | Core.Def helper, arguments
        when Hashtbl.find_opt component helper
             = Hashtbl.find_opt component caller
             && not (List.exists (recursive callee count) arguments) ->
          let argument = function
            | Core.Var index -> shape env (List.nth bindings index)
            | _ -> opaque
          in
          record
            ~corner:(corner ~guarded:false caller 0)
            caller (Lazy.force parameters) size helper
            (List.map argument arguments);
          true
      | _ -> false
    in
    let rec select callee bindings count args tree =
      Core.tick core;
      match (tree, args) with
      | Core.Bind rest, arg :: args ->
          select callee (arg :: bindings) (count + 1) args rest
      | Core.Split { slot; data; branches; index_refinements = None }, []
        when slot = count - 1 && Session.Ids.mem e.session.higher_inductive data
        -> (
          match
            Session.point_with e callee data (Iarray.get branches) bindings
          with
          | Some (env, term) -> follow callee env (List.length env) term
          | None -> false)
      | _ -> false
    in
    match Core.spine_view [] term with
    | Core.Def callee, args
      when Hashtbl.find_opt component callee = Hashtbl.find_opt component caller
      -> (
        match List.find_opt (fun (id, _, _, _) -> id = callee) functions with
        | Some (_, _, _, tree) when select callee [] 0 args tree -> Some args
        | _ -> None)
    | _ -> None
  in
  {
    guarding;
    view;
    found_instances;
    bind_count;
    path_call;
    field_call;
    reduce_away;
    forward;
  }
