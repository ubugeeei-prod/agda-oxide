let create e captures (group : Termination_group.t) matrix shapes reduction
    calls =
  let core = e.Session.core in
  let may_call, environment_slots, refresh_environment =
    Termination_terms.(may_call, environment_slots, refresh_environment)
  in
  let shift = Termination_inline.shift in
  let functions, parents = Termination_group.(group.functions, group.parents) in
  let structural_column, no_leaf, current, sized, sizes =
    Termination_compare.
      ( matrix.structural_column,
        matrix.no_leaf,
        matrix.current,
        matrix.sized,
        matrix.sizes )
  in
  let shape, forced_shape, inlined =
    Termination_shape.(shapes.shape, shapes.forced_shape, shapes.inlined)
  in
  let found_instances, bind_count =
    Termination_reduction.(reduction.found_instances, reduction.bind_count)
  in
  (* Compare the original branch's parameters when a recursive call is found.
     Analysis beneath a lambda may already have extended its own context. *)
  let patterns env size = function
    | [] -> lazy []
    | parameters when size < 64 ->
        Lazy.from_val
          (List.rev_map
             (fun level ->
               Core.force_operand core (List.nth env (size - 1 - level)))
             parameters)
    | parameters ->
        lazy
          (let slots = environment_slots core size env in
           let rec collect (slots @ local) found = function
             | [] -> found
             | level :: rest ->
                 collect slots (slots.(size - 1 - level) :: found) rest
           in
           collect slots [] parameters [@nontail])
  in
  (* A local definition, such as [using p ← e], stands for its value where
     it is used, as Agda substitutes it. Its calls are compared at each
     leaf below it that uses it, whose patterns later splits may have
     refined: matching a balance proof can show that an index decreases. *)
  (* An indexed pattern may bind a field already fixed by its target.
     Sizes additionally need the types of variables bounded by [Size< u]. *)
  let remember_type level domain types =
    match domain with
    | _ when sized -> (level, domain) :: types
    | Core.VDef (id, _) when id = core.faces.path -> (level, domain) :: types
    | Core.VDef (id, _) -> (
        match Session.datatype_of e id with
        | Some info when info.Core.indices > 0 -> (level, domain) :: types
        | _ -> types)
    | _ -> types
  in
  (* Only another Pi can supply a domain or introduce an eta argument.
     An applied datatype stays a datatype under every branch refinement.
     Look through at most one saturated alias with no splits, so a type
     such as [GroupEquiv G H] need not evaluate its group arguments. *)
  let datatype_result body =
    let rec head alias count = function
      | Core.App (fn, _) when count < 32 -> head alias (count + 1) fn
      | Core.Def id when id >= 0 -> (
          let entry = Core.global core id in
          match entry.Core.definition with
          | Core.Datatype _ -> true
          | Core.Function { Core.tree = Some tree; Core.builtin = None; _ }
            when alias && not entry.sealed ->
              peel count tree
          | _ -> false)
      | _ -> false
    and peel count = function
      | Core.Bind tree when count > 0 -> peel (count - 1) tree
      | Core.Body result when count = 0 -> head false 0 result
      | _ -> false
    in
    core.faces.path >= 0
    && core.operand_capture = None
    && (not (Core.rewriting_active core))
    && head true 0 body
  in
  let argument remaining types size =
    match Option.map (Core.force core) remaining with
    | Some (Core.VPi (_, domain, closure)) ->
        let types = remember_type size domain types in
        if datatype_result closure.Core.body then (None, types)
        else
          (Some (Core.instantiate core closure (Core.VRigid (size, []))), types)
    | _ -> (None, types)
  in
  (* The types of the fields of [constructor] when it matches a variable of
     type [type_], read in [env]: the fields are the variables from level
     [size] on. A field that is an index of the constructor's target is
     solved by the matched variable's index, as unification solves it:
     [suc {i} j n] against [Nat k] gives [i = k]. *)
  let field_types (info : Core.datatype) data constructor type_ env size count
      types =
    match Core.force core (Core.eval core env (Core.quote core size type_)) with
    | Core.VDef (id, spine) when id = data ->
        let arguments = Session.arguments_of_spine e spine in
        let parameters =
          List.filteri (fun i _ -> i < info.Core.parameters) arguments
        and indices =
          List.filteri (fun i _ -> i >= info.parameters) arguments
        in
        let rec fields index type_ types =
          Core.tick core;
          match Core.force core type_ with
          | Core.VPi (_, domain, closure) when index < count ->
              fields (index + 1)
                (Core.instantiate core closure (Core.VRigid (size + index, [])))
                (remember_type (size + index) domain types)
          | target -> (types, target)
        in
        let types, target =
          fields 0
            (List.fold_left (Session.instantiate_pi e)
               (Core.global core constructor).Core.type_value parameters)
            types
        in
        let targets =
          match target with
          | Core.VDef (_, spine) ->
              List.filteri
                (fun i _ -> i >= info.parameters)
                (Session.arguments_of_spine e spine)
          | _ -> raise (Core.Internal "constructor target")
        in
        let aliases =
          List.fold_left2
            (fun found target index ->
              match (Core.force core target, Core.force core index) with
              | Core.VRigid (level, []), forced
                when level >= size
                     && (not (List.mem_assoc level found))
                     && (sized
                        ||
                        match forced with
                        | Core.VRigid (prior, []) -> prior < size
                        | _ -> false) ->
                  (level, index) :: found
              (* A variable already in scope that an index equation solves
                 by a term that is no pattern, such as [∞], is that term: a
                 dot pattern, which Agda's [compareVar] cannot see a
                 variable below. The case tree keeps only pattern-like
                 solutions. *)
              | (Core.VDef (id, _) as solution), Core.VRigid (level, [])
                when sized && id <> sizes.successor
                     && (not (List.mem_assoc level found))
                     && not
                          (Core.free_in
                             (size + count - 1 - level)
                             (Core.quote core (size + count) solution)) ->
                  (level, solution) :: found
              | _ -> found)
            [] targets indices
        in
        (types, aliases)
    | _ -> (types, [])
  in
  (* Agda's [usableSizeVars]: a pattern variable can witness a decrease
     through its bound [Size< u] when it is bound under a constructor of a
     datatype or of a record declared inductive without eta, or under a size
     successor, or at the top after a coinductive projection. Another
     record constructor does not count, and a coinductive one hides its
     fields.
     A column that is not structural ([setMasks]) offers only its bare
     variable. [after] tells, for each column, whether the last projection
     before it was coinductive. *)
  let usable_variables ~after ~counts parameters =
    let rec visit ~counts flag found value =
      Core.tick core;
      match Core.force core value with
      | Core.VRigid (level, []) -> if flag then level :: found else found
      | Core.VCon (constructor, fields) when counts ->
          (* [isEtaOrCoinductiveRecordConstructor]: a record counts as
             coinductive unless it is declared inductive. No clause matches
             a coinductive record's constructor. *)
          let data = (Core.constructor_info core constructor).Core.datatype in
          let flag =
            match Session.datatype_of e data with
            | Some { Core.record = true; _ } ->
                (not (Core.eta_record core data))
                && Session.Ids.mem e.session.inductive_records data
            | _ -> true
          in
          List.fold_left
            (fun found field ->
              let field = Core.force_operand core field in
              visit ~counts flag found field)
            found fields
      (* A size column always counts, so it needs no test here. *)
      | Core.VDef (id, [ Core.EApp inner ]) when id = sizes.successor ->
          let inner = Core.force_operand core inner in
          visit ~counts true found inner
      | _ -> found
    in
    List.fold_left
      (fun (column, found) value ->
        (column + 1, visit ~counts:(counts column) (after column) found value))
      (0, []) parameters
    |> snd
  in
  (* The columns of a function defined by the clauses of a field: those of
     the function the field belongs to come first, and the projection
     between them is coinductive or not. *)
  let rec segments id =
    match Hashtbl.find_opt parents id with
    | None -> [ (0, false) ]
    | Some (parent, record, _) ->
        let before = bind_count parent in
        let coinductive =
          Session.Ids.mem e.session.coinductive record
          || Session.builtin e "INFINITY" = Some record
        in
        (before, coinductive) :: segments parent
  in
  let after caller =
    let segments = segments caller in
    (* The last segment starts at column 0. *)
    fun column -> snd (List.find (fun (start, _) -> start <= column) segments)
  in
  (* Agda eta-expands a clause over the rest of its type before checking it
     ([etaExpandClause]): the body is applied to new parameters. *)
  let expand remaining types env size parameters term =
    let rec go count remaining types env size parameters =
      Core.tick core;
      match Core.force core remaining with
      | Core.VPi (_, domain, closure) ->
          go (count + 1)
            (Core.instantiate core closure (Core.VRigid (size, [])))
            ((size, domain) :: types)
            ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
            (size + 1) (size :: parameters)
      | _ ->
          let rec apply term index =
            if index < 0 then term
            else apply (Core.App (term, Core.Var index)) (index - 1)
          in
          (apply (shift 0 count term) (count - 1), types, env, size, parameters)
    in
    match remaining with
    | Some remaining when may_call functions term -> (
        (* A resolved datatype head survives substitution of the branch
           variables. Quoting its indices cannot reveal an eta argument.
           Keep walking the original clause for recursive calls. *)
        match remaining with
        | Core.VDef (id, _)
          when id >= 0
               && core.operand_capture = None
               && (not (Core.rewriting_active core))
               && Option.is_some (Session.datatype_of e id) ->
            (term, types, env, size, parameters)
        | _ -> (
            (* Only a function type adds parameters, and quotation keeps
               the weak head. A remaining path or datatype need not be
               normalized only to find that nothing is expanded. *)
            match Core.force core remaining with
            | Core.VPi _ ->
                go 0
                  (Core.eval core env (Core.quote core size remaining))
                  types env size parameters
            | _ -> (term, types, env, size, parameters)))
    | _ -> (term, types, env, size, parameters)
  in
  let rec walk ~remaining ~types caller tree env size parameters lets =
    match tree with
    | Core.Bind rest ->
        let remaining, types = argument remaining types size in
        walk ~remaining ~types caller rest
          ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
          (size + 1) (size :: parameters) lets
    | Core.Bound (term, rest) ->
        walk ~remaining ~types caller rest
          ({ Core.operand_raw = shape env term } :: env)
          (size + 1) parameters ((term, size) :: lets)
    | Core.Unreachable | Core.Copattern _ -> ()
    | Core.Body term -> (
        match inlined env size term with
        | Core.Lam (_, body) ->
            (* A lambda at the start of the body is one more parameter. *)
            let remaining, types = argument remaining types size in
            walk ~remaining ~types caller (Core.Body body)
              ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
              (size + 1) (size :: parameters) lets
        | term ->
            let term, types, env, size, parameters =
              expand remaining types env size parameters term
            in
            let parameters = patterns env size parameters in
            let usable =
              lazy
                (usable_variables ~after:(after caller)
                   ~counts:(structural_column caller) (Lazy.force parameters))
            in
            current := (env, size, types, usable);
            (* The newest definitions come first, so a definition used by
               another is reached after it. *)
            let used =
              List.fold_left
                (fun used (bound, level) ->
                  if
                    Core.free_in (size - 1 - level) term
                    || List.exists
                         (fun (other, at) ->
                           Core.free_in (at - 1 - level) other)
                         used
                  then (bound, level) :: used
                  else used)
                [] lets
            in
            List.iter
              (fun (bound, level) ->
                if may_call functions bound then
                  (* Agda substitutes the definition where it is used, maybe
                     in an argument, so its calls are not taken as guarded. *)
                  calls ~guarded:false caller parameters
                    (Context.drop (size - level) env)
                    size (found_instances bound))
              used;
            calls ~guarded:true caller parameters env size
              (found_instances term);
            current := no_leaf)
    | Core.Split_literal { cases; fallback; _ } ->
        (* Strings and characters have no constructor fields to descend into. *)
        Iarray.iter
          (fun (_, subtree) ->
            Core.tick core;
            walk ~remaining ~types caller subtree env size parameters lets)
          cases;
        walk ~remaining ~types caller fallback env size parameters lets
    | Core.Split { slot; data; branches; index_refinements } ->
        let info = Option.get (Session.datatype_of e data) in
        let descend ?(types = types) ordinal subtree ~refresh env size =
          let refinements =
            match index_refinements with
            | None -> []
            | Some branches -> Iarray.get branches ordinal
          in
          let rec update index values = function
            | [] -> values
            | (next, term) :: remaining as refinements -> (
                match values with
                | value :: tail ->
                    if index = next then
                      let value =
                        if Session.Ids.length e.session.higher_inductive = 0
                        then shape env term
                        else forced_shape env term
                      in
                      { Core.operand_raw = value }
                      :: update (index + 1) tail remaining
                    else value :: update (index + 1) tail refinements
                | [] -> raise (Core.Internal "termination index refinement"))
          in
          let env = update 0 env refinements in
          let env =
            if refresh || refinements <> [] then
              refresh_environment core size env
            else env
          in
          walk ~remaining ~types caller subtree env size parameters lets
        in
        Iarray.iteri
          (fun ordinal branch ->
            match branch with
            | None -> ()
            | Some (count, subtree) -> (
                let constructor = info.Core.constructors.(ordinal) in
                match
                  Core.force core
                    (Core.force_operand core (List.nth env (size - 1 - slot)))
                with
                | Core.VRigid (variable, []) ->
                    let types, aliases =
                      match List.assoc_opt variable types with
                      | Some type_
                        when sized
                             || count > 0 && info.indices > 0
                                && Option.is_some
                                     (Core.constructor_info core constructor)
                                       .Core.index_fields ->
                          field_types info data constructor type_ env size count
                            types
                      | _ -> (types, [])
                    in
                    (* Build the pattern with its rigid aliases in place.
                       An outer constructor will read this entire value
                       when the environment is refreshed after a split. *)
                    let fields =
                      List.init count (fun index ->
                          match List.assoc_opt (size + index) aliases with
                          | Some (Core.VRigid (prior, []) as value)
                            when prior < size ->
                              value
                          | _ -> Core.VRigid (size + index, []))
                    in
                    let value =
                      List.fold_left (Core.apply core)
                        (Core.eval core [] (Core.Con constructor))
                        fields
                    in
                    let extended =
                      List.fold_left
                        (fun env field -> { Core.operand_raw = field } :: env)
                        env fields
                    in
                    let total = size + count in
                    let index = total - 1 - variable in
                    let substituted =
                      List.mapi
                        (fun position current ->
                          if position = index then { Core.operand_raw = value }
                          else if sized then
                            match
                              List.assoc_opt (total - 1 - position) aliases
                            with
                            | Some alias -> { Core.operand_raw = alias }
                            | None -> current
                          else current)
                        extended
                    in
                    descend ~types ordinal subtree ~refresh:true substituted
                      total
                | Core.VCon (found, fields) when found = constructor ->
                    descend ordinal subtree ~refresh:false
                      (Core.push_fields fields env)
                      (size + count)
                | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number) -> (
                    match
                      (Session.builtin e "ZERO", Session.builtin e "SUC")
                    with
                    | Some zero, _
                      when constructor = zero && Core.natural_zero number ->
                        descend ordinal subtree ~refresh:false env size
                    | _, Some suc
                      when constructor = suc && not (Core.natural_zero number)
                      ->
                        descend ordinal subtree ~refresh:false
                          ({
                             Core.operand_raw =
                               Core.VLit (Core.natural_pred number);
                           }
                          :: env)
                          (size + 1)
                    | _ -> ())
                | _ ->
                    (* An eta-record split on a neutral value projects. *)
                    let scrutinee =
                      Core.force_operand core (List.nth env (size - 1 - slot))
                    in
                    let fields = ref [] in
                    Array.iteri
                      (fun field projection ->
                        fields :=
                          {
                            Core.operand_raw =
                              Core.project core scrutinee field projection;
                          }
                          :: !fields)
                      info.projections;
                    if List.length !fields = count then
                      descend ordinal subtree ~refresh:false
                        (Core.push_fields !fields env)
                        (size + count)))
          branches
  in
  (* Keep the runtime prefix positions, but give each defined slot its
     original value in the clause telescope. For example a captured [rest]
     can be [z ∷ ys], whose fields are the remaining fresh parameters.
     Its matrix row and column above are both unknown. *)
  let start caller tree =
    let remaining = Some (Core.global core caller).Core.type_value in
    match List.assoc_opt caller captures with
    | None -> walk ~remaining ~types:[] caller tree [] 0 [] []
    | Some capture ->
        let arity = Iarray.length capture in
        let rec prefix ~remaining ~types tree env size parameters =
          if size = arity then
            let refined =
              List.mapi
                (fun index original ->
                  Core.tick core;
                  match Iarray.get capture (size - 1 - index) with
                  | None -> original
                  | Some value ->
                      let term = Core.quote core size value in
                      {
                        Core.operand_raw =
                          (if Session.Ids.length e.session.higher_inductive = 0
                           then shape env term
                           else forced_shape env term);
                      })
                env
            in
            walk ~remaining ~types caller tree refined size parameters []
          else
            match tree with
            | Core.Bind rest ->
                let remaining, types = argument remaining types size in
                prefix ~remaining ~types rest
                  ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
                  (size + 1) (size :: parameters)
            | _ -> raise (Core.Internal "termination capture prefix")
        in
        prefix ~remaining ~types:[] tree [] 0 []
  in
  start
