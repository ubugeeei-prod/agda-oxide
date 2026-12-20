module Group = Termination_group
module Terms = Termination_terms

type t = {
  guarding : int -> int -> bool;
  view : Term.term -> Term.term * Group.elimination list;
  has_found : Term.term -> bool;
  found_instances : Term.term -> Term.term;
  bind_count : int -> int;
  path_call :
    Term.term ->
    Group.elimination list ->
    (Term.term * Term.term * Term.term * Term.term) list ->
    Term.term
    * Group.elimination list
    * (Term.term * Term.term * Term.term * Term.term) list;
  field_call : Term.term -> Group.field_call;
  reduce_away :
    ?field:(int * int) * Term.value list Lazy.t * int ->
    int ->
    int ->
    Term.operand list ->
    Term.term list ->
    (Term.term * bool) list option;
  forward :
    int ->
    Term.value list Lazy.t ->
    Term.operand list ->
    int ->
    Term.term ->
    Term.term list option;
}

(* A reflected dictionary can be a single constructor wrapping a worker.
   Only redirect its projection if the worker takes the exact same prefix
   of variables. Other uses still call the dictionary itself. *)
let dictionary_workers (e : Session.state) component id tree =
  let rec forwards arity = function
    | [] -> arity = 0
    | Term.Var index :: rest when index = arity - 1 -> forwards index rest
    | _ -> false
  in
  let rec body arity = function
    | Term.Bind tree ->
        Term.tick e.core;
        body (arity + 1) tree
    | Term.Body term -> (
        match Term.spine_view [] term with
        | Term.Con ctor, (_ :: _ as fields) ->
            let info = Term.constructor_info e.core ctor in
            let owner = info.Term.datatype in
            if
              info.fields <> List.length fields
              || Session.Ids.mem e.session.coinductive owner
              || not (Term.datatype_info e.core owner).Term.record
            then None
            else
              let worker field =
                Term.tick e.core;
                let field = Unify.instantiate_solved e.core arity field in
                match Term.spine_view [] field with
                | Term.Def target, args
                  when target <> id && forwards arity args
                       && Hashtbl.find_opt component target
                          = Some (Hashtbl.find component id) ->
                    Some target
                | _ -> None
              in
              Some (owner, arity, Array.of_list (List.map worker fields))
        | _ -> None)
    | _ -> None
  in
  body 0 tree

let create (e : Session.state) (group : Group.t)
    (matrix : Termination_compare.matrix) (shapes : Termination_shape.t) =
  let core = e.core in
  let group_member = Terms.group_member in
  let coinductive_projection = Group.coinductive_projection in
  let substitute = Termination_inline.substitute in
  let ( functions,
        component,
        confirmed,
        recursive,
        with_confirmed,
        copatterns,
        guarded_group,
        corner ) =
    ( group.functions,
      group.component,
      group.confirmed,
      group.recursive,
      group.with_confirmed,
      group.copatterns,
      group.guarded_group,
      group.corner )
  in
  let opaque, record = (matrix.opaque, matrix.record) in
  let shape = shapes.shape in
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
    let head, arguments = Term.spine_view [] term in
    let applied = List.map (fun argument -> Group.Apply argument) arguments in
    match head with
    | Term.Proj (record, field, projection) ->
        let owner =
          match Session.Ids.find_opt e.session.fields projection with
          | Some (owner, _) -> owner
          | None -> -1
        in
        let head, eliminations = view record in
        (head, eliminations @ (Group.Project (owner, field) :: applied))
    | Term.Def projection -> (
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
                  @ Group.Project (owner, field)
                    :: List.map (fun argument -> Group.Apply argument) rest )
            | None -> (head, applied))
        | _ -> (head, applied))
    | _ -> (head, applied)
  in
  (* An instance that search found stands in the clause as the term the
     search found, as in Agda's clause: the solution's value has already
     unfolded it, which would hide the call to the instance and its fields. *)
  let rec has_found = function
    | Term.Meta meta -> Session.Ids.mem e.session.instance_terms meta
    | Term.App (fn, argument) -> has_found fn || has_found argument
    | Term.Lam (_, body) | Term.Proj (body, _, _) -> has_found body
    | Term.Pi (_, domain, body) -> has_found domain || has_found body
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        has_found level
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        false
  in
  let rec found_instances fuel term =
    match term with
    | Term.Meta _ | Term.App _ -> (
        let head, arguments = Term.spine_view [] term in
        let arguments = List.map (found_instances fuel) arguments in
        let apply head =
          List.fold_left (fun fn argument -> Term.App (fn, argument)) head
        in
        match head with
        | Term.Meta meta when fuel > 0 -> (
            match Session.Ids.find_opt e.session.instance_terms meta with
            | Some (count, found) when List.length arguments >= count ->
                Term.tick core;
                let given = Array.of_list (Context.take count arguments) in
                apply
                  (found_instances (fuel - 1) (substitute count given found))
                  (Context.drop count arguments)
            | _ -> apply head arguments)
        | head -> apply (found_instances fuel head) arguments)
    | Term.Lam (binder, body) -> Term.Lam (binder, found_instances fuel body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi (binder, found_instances fuel domain, found_instances fuel body)
    | Term.Proj (record, field, projection) ->
        Term.Proj (found_instances fuel record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (found_instances fuel level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (found_instances fuel level))
    | Term.Sort (Term.Strict level) ->
        Term.Sort (Term.Strict (found_instances fuel level))
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
  in
  let found_instances term =
    if Session.Ids.length e.session.instance_terms = 0 || not (has_found term)
    then term
    else found_instances 64 term
  in
  let dictionaries =
    match functions with
    | _ :: _ :: _
      when (not guarded_group)
           && Session.Ids.length e.session.instance_registrations > 0 ->
        List.filter_map
          (fun (id, _, _, tree) ->
            match Session.Ids.find_opt e.session.instance_registrations id with
            | Some Session.Reflected_instance ->
                Option.map
                  (fun worker -> (id, worker))
                  (dictionary_workers e component id tree)
            | _ -> None)
          functions
    | _ -> []
  in
  (* A projection of a call to a definition by copatterns is a call to the
     function of that field, given the arguments before and after the
     projection, as Agda's clauses for the field eliminate both: the
     recursive [xs == ys] in [_==_ {{eqList}} (x ∷ xs) (y ∷ ys)] calls the
     field's function with [xs] and [ys]. Guarded groups keep counting the
     projections that guard a call. *)
  let rec through_fields callee arguments = function
    | Group.Apply argument :: rest ->
        through_fields callee (argument :: arguments) rest
    | Group.Project (owner, field) :: rest as eliminations -> (
        match Hashtbl.find_opt copatterns callee with
        | Some (_, fields)
          when field < Iarray.length fields
               && Iarray.get fields field <> Term.erased ->
            through_fields (Iarray.get fields field) arguments rest
        | _ -> (
            match List.assoc_opt callee dictionaries with
            | Some (record, arity, workers)
              when record = owner && field >= 0
                   && field < Array.length workers
                   && List.length arguments = arity -> (
                match workers.(field) with
                | Some target -> through_fields target arguments rest
                | None -> (callee, List.rev arguments, eliminations))
            | _ -> (callee, List.rev arguments, eliminations)))
    | [] -> (callee, List.rev arguments, [])
  in
  let projected eliminations =
    List.exists
      (function Group.Project _ -> true | Group.Apply _ -> false)
      eliminations
  in
  let rec path_call head eliminations extra =
    match (head, eliminations) with
    | ( Term.Def id,
        Group.Apply level
        :: Group.Apply family
        :: Group.Apply left
        :: Group.Apply right
        :: Group.Apply path
        :: Group.Apply point
        :: rest )
      when (Term.global core id).Term.definition
           = Term.Primitive Term.Path_apply ->
        (* An interval pattern occupies a column, followed by the
           arguments of the family. Also scan the four implicit terms
           for calls, outside the guarded position. *)
        Term.tick core;
        let head, prefix = view path in
        path_call head
          (prefix @ (Group.Apply point :: rest))
          ((level, family, left, right) :: extra)
    | _ -> (head, eliminations, extra)
  in
  let projected_call head eliminations =
    match path_call head eliminations [] with
    | Term.Def callee, eliminations, extra when group_member callee functions ->
        let target, arguments, rest = through_fields callee [] eliminations in
        if
          (target <> callee || (extra <> [] && rest = []))
          && group_member target functions
        then Group.Field (target, arguments, List.rev extra, rest)
        else Group.Ordinary
    | _ -> Group.Ordinary
  in
  let rec applies_path = function
    | Term.App (fn, _) -> applies_path fn
    | Term.Def id ->
        (Term.global core id).Term.definition = Term.Primitive Term.Path_apply
    | _ -> false
  in
  let field_call term =
    match term with
    | Term.App _
      when (not guarded_group) && core.faces.path >= 0 && applies_path term ->
        let head, eliminations = view term in
        projected_call head eliminations
    | (Term.App _ | Term.Proj _)
      when (not guarded_group)
           && (dictionaries <> [] || Hashtbl.length copatterns > 0) ->
        let head, eliminations = view term in
        if projected eliminations then projected_call head eliminations
        else Group.Ordinary
    | _ -> Group.Ordinary
  in
  let bind_count id =
    let rec binds = function Term.Bind rest -> 1 + binds rest | _ -> 0 in
    List.fold_left
      (fun found (other, _, _, tree) ->
        if other = id then binds tree else found)
      0 functions
  in
  (* Only a variable or a constructor applied to variables gives the selected
     branch its original structural arguments without unfolding a call. *)
  let variable = function Term.Var _ -> true | _ -> false in
  let direct term =
    Term.tick core;
    match Term.spine_view [] term with
    | Term.Var _, [] -> true
    | Term.Con _, fields -> List.for_all variable fields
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
          Term.tick core;
          match tree with
          | Term.Bind rest -> (
              match arguments with
              | argument :: remaining ->
                  select rest
                    (lazy
                       (with_confirmed (fun () ->
                            Eval.force core (Eval.eval core env argument)))
                    :: values)
                    (count + 1) (Some argument :: sources) bound remaining
              | [] -> None)
          | Term.Bound (term, rest) ->
              if recursive count term then None
              else
                (* A local definition uses the arguments it mentions, which
                   [used] finds through [bound]. *)
                select rest
                  (lazy
                     (Eval.eval core
                        (List.map
                           (fun value ->
                             { Term.operand_raw = Lazy.force value })
                           values)
                        term)
                  :: values)
                  (count + 1) (None :: sources) ((count, term) :: bound)
                  arguments
          | Term.Body term when Option.is_some field -> (
              (* A mixed branch captures variables and may leave trailing
                 arguments for the helper. Require a saturated receiver. *)
              match (field, Term.spine_view [] term) with
              | Some ((owner, index), parameters, size), (Term.Def helper, args)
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
                            | Term.Var i -> Lazy.force (List.nth values i)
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
          | Term.Body term ->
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
                        Term.free_in (count - 1 - scope) term
                        || List.exists
                             (fun (outer, body) ->
                               Term.free_in (outer - 1 - scope) body)
                             needed
                      then (scope, other) :: needed
                      else needed)
                    [] bound
                in
                let used index =
                  Term.free_in index term
                  || List.exists
                       (fun (scope, other) ->
                         index >= count - scope
                         && Term.free_in (index - (count - scope)) other)
                       needed
                in
                (* An argument that is the whole right side keeps the
                   guardedness of the call. *)
                let direct index =
                  match term with Term.Var other -> other = index | _ -> false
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
          | Term.Unreachable | Term.Copattern _ -> None
          | Term.Split_literal { slot; cases; fallback } -> (
              match Lazy.force (List.nth values (count - 1 - slot)) with
              | Term.VLit literal ->
                  select
                    (Eval.literal_branch core cases fallback literal 0
                       (Iarray.length cases))
                    values count sources bound arguments
              | _ -> None)
          | Term.Split { slot; data; branches; _ } -> (
              let scrutinee = Lazy.force (List.nth values (count - 1 - slot))
              and source = List.nth sources (count - 1 - slot) in
              let branch ordinal fields =
                match Iarray.get branches ordinal with
                | Some (fields_count, subtree)
                  when List.length fields = fields_count ->
                    select subtree
                      (Terms.lazy_fields core fields @ values)
                      (count + fields_count)
                      (List.map (fun _ -> source) fields @ sources)
                      bound arguments
                | _ -> None
              in
              match scrutinee with
              | Term.VCon (constructor, fields) ->
                  branch (Term.constructor_info core constructor).Term.ordinal
                    fields
              | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) -> (
                  match (Session.builtin e "ZERO", Session.builtin e "SUC") with
                  | Some zero, _ when Term.natural_zero number ->
                      branch (Term.constructor_info core zero).Term.ordinal []
                  | _, Some suc when not (Term.natural_zero number) ->
                      branch (Term.constructor_info core suc).Term.ordinal
                        [
                          {
                            Term.operand_raw =
                              Term.VLit (Term.natural_pred number);
                          };
                        ]
                  | _ -> None)
              | (Term.VRigid _ | Term.VDef _ | Term.VBlocked _)
                when Term.eta_record core data
                     &&
                     match scrutinee with
                     | Term.VBlocked (id, _, blocker) ->
                         blocker = Term.undefined id
                         && Hashtbl.find_opt component id = Some root
                     | _ -> true ->
                  (* The hidden tree of a recursive call blocks reduction,
                     but an eta record still splits into projections.
                     [branch] keeps the original call as the source of
                     each field used by the selected clause. *)
                  let info = Term.datatype_info core data in
                  let fields = ref [] in
                  Array.iteri
                    (fun field projection ->
                      fields :=
                        {
                          Term.operand_raw =
                            Eval.project core scrutinee field projection;
                        }
                        :: !fields)
                    info.Term.projections;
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
      match Term.spine_view [] body with
      | Term.Def helper, arguments
        when Hashtbl.find_opt component helper
             = Hashtbl.find_opt component caller
             && not (List.exists (recursive callee count) arguments) ->
          let argument = function
            | Term.Var index -> shape env (List.nth bindings index)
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
      Term.tick core;
      match (tree, args) with
      | Term.Bind rest, arg :: args ->
          select callee (arg :: bindings) (count + 1) args rest
      | Term.Split { slot; data; branches; index_refinements = None }, []
        when slot = count - 1 && Session.Ids.mem e.session.higher_inductive data
        -> (
          match
            Session.point_with e callee data (Iarray.get branches) bindings
          with
          | Some (env, term) -> follow callee env (List.length env) term
          | None -> false)
      | _ -> false
    in
    match Term.spine_view [] term with
    | Term.Def callee, args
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
    has_found;
    found_instances;
    bind_count;
    path_call;
    field_call;
    reduce_away;
    forward;
  }
