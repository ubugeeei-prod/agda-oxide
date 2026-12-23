let create (e : Session.state) captures (group : Termination_group.t)
    (matrix : Termination_compare.matrix) (shapes : Termination_shape.t)
    (reduction : Termination_reduction.t) (calls : Termination_calls.t) =
  let core = e.core in
  let may_call, environment_slots, refresh_environment =
    Termination_terms.(may_call, environment_slots, refresh_environment)
  in
  let shift = Termination_inline.shift in
  let functions, parents = (group.functions, group.parents) in
  let structural_column, no_leaf, current, sized, sizes =
    ( matrix.structural_column,
      matrix.no_leaf,
      matrix.current,
      matrix.sized,
      matrix.sizes )
  in
  let shape, forced_shape, inlined =
    (shapes.shape, shapes.forced_shape, shapes.inlined)
  in
  let found_instances, bind_count =
    (reduction.found_instances, reduction.bind_count)
  in
  (* Compare the original branch's parameters when a recursive call is found.
     Analysis beneath a lambda may already have extended its own context. *)
  let patterns env size = function
    | [] -> lazy []
    | parameters when size < 64 ->
        Lazy.from_val
          (List.rev_map
             (fun level ->
               Eval.force_operand core (List.nth env (size - 1 - level)))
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
    | Term.VDef (id, _) when id = core.faces.path -> (level, domain) :: types
    | Term.VDef (id, _) -> (
        match Session.datatype_of e id with
        | Some info when info.Term.indices > 0 -> (level, domain) :: types
        | _ -> types)
    | _ -> types
  in
  (* Only another Pi can supply a domain or introduce an eta argument.
     An applied datatype stays a datatype under every branch refinement.
     Look through at most one saturated alias with no splits, so a type
     such as [GroupEquiv G H] need not evaluate its group arguments. *)
  let datatype_result body =
    let rec head alias count = function
      | Term.App (fn, _) when count < 32 -> head alias (count + 1) fn
      | Term.Def id when id >= 0 -> (
          let entry = Term.global core id in
          match entry.Term.definition with
          | Term.Datatype _ -> true
          | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
            when alias && not entry.sealed ->
              peel count tree
          | _ -> false)
      | _ -> false
    and peel count = function
      | Term.Bind tree when count > 0 -> peel (count - 1) tree
      | Term.Body result when count = 0 -> head false 0 result
      | _ -> false
    in
    core.faces.path >= 0
    && core.operand_capture = None
    && (not (Eval.rewriting_active core))
    && head true 0 body
  in
  let argument remaining types size =
    match Option.map (Eval.force core) remaining with
    | Some (Term.VPi (_, domain, closure)) ->
        let types = remember_type size domain types in
        if datatype_result closure.Term.body then (None, types)
        else
          (Some (Eval.instantiate core closure (Term.VRigid (size, []))), types)
    | _ -> (None, types)
  in
  (* The types of the fields of [constructor] when it matches a variable of
     type [type_], read in [env]: the fields are the variables from level
     [size] on. A field that is an index of the constructor's target is
     solved by the matched variable's index, as unification solves it:
     [suc {i} j n] against [Nat k] gives [i = k]. *)
  let field_types (info : Term.datatype) data constructor type_ env size count
      types =
    match Eval.force core (Eval.eval core env (Eval.quote core size type_)) with
    | Term.VDef (id, spine) when id = data ->
        let arguments = Session.arguments_of_spine e spine in
        let parameters = List.filteri (fun i _ -> i < info.parameters) arguments
        and indices =
          List.filteri (fun i _ -> i >= info.parameters) arguments
        in
        let rec fields index type_ types =
          Term.tick core;
          match Eval.force core type_ with
          | Term.VPi (_, domain, closure) when index < count ->
              fields (index + 1)
                (Eval.instantiate core closure (Term.VRigid (size + index, [])))
                (remember_type (size + index) domain types)
          | target -> (types, target)
        in
        let types, target =
          fields 0
            (List.fold_left (Session.instantiate_pi e)
               (Term.global core constructor).Term.type_value parameters)
            types
        in
        let targets =
          match target with
          | Term.VDef (_, spine) ->
              List.filteri
                (fun i _ -> i >= info.parameters)
                (Session.arguments_of_spine e spine)
          | _ -> raise (Term.Internal "constructor target")
        in
        let aliases =
          List.fold_left2
            (fun found target index ->
              match (Eval.force core target, Eval.force core index) with
              | Term.VRigid (level, []), forced
                when level >= size
                     && (not (List.mem_assoc level found))
                     && (sized
                        ||
                        match forced with
                        | Term.VRigid (prior, []) -> prior < size
                        | _ -> false) ->
                  (level, index) :: found
              (* A variable already in scope that an index equation solves
                 by a term that is no pattern, such as [∞], is that term: a
                 dot pattern, which Agda's [compareVar] cannot see a
                 variable below. The case tree keeps only pattern-like
                 solutions. *)
              | (Term.VDef (id, _) as solution), Term.VRigid (level, [])
                when sized && id <> sizes.successor
                     && (not (List.mem_assoc level found))
                     && not
                          (Term.free_in
                             (size + count - 1 - level)
                             (Eval.quote core (size + count) solution)) ->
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
      Term.tick core;
      match Eval.force core value with
      | Term.VRigid (level, []) -> if flag then level :: found else found
      | Term.VCon (constructor, fields) when counts ->
          (* [isEtaOrCoinductiveRecordConstructor]: a record counts as
             coinductive unless it is declared inductive. No clause matches
             a coinductive record's constructor. *)
          let data = (Term.constructor_info core constructor).Term.datatype in
          let flag =
            match Session.datatype_of e data with
            | Some { Term.record = true; _ } ->
                (not (Term.eta_record core data))
                && Session.Ids.mem e.session.inductive_records data
            | _ -> true
          in
          List.fold_left
            (fun found field ->
              let field = Eval.force_operand core field in
              visit ~counts flag found field)
            found fields
      (* A size column always counts, so it needs no test here. *)
      | Term.VDef (id, [ Term.EApp inner ]) when id = sizes.successor ->
          let inner = Eval.force_operand core inner in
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
      Term.tick core;
      match Eval.force core remaining with
      | Term.VPi (_, domain, closure) ->
          go (count + 1)
            (Eval.instantiate core closure (Term.VRigid (size, [])))
            ((size, domain) :: types)
            ({ Term.operand_raw = Term.VRigid (size, []) } :: env)
            (size + 1) (size :: parameters)
      | _ ->
          let rec apply term index =
            if index < 0 then term
            else apply (Term.App (term, Term.Var index)) (index - 1)
          in
          (apply (shift 0 count term) (count - 1), types, env, size, parameters)
    in
    match remaining with
    | Some remaining when may_call functions term -> (
        (* A resolved datatype head survives substitution of the branch
           variables. Quoting its indices cannot reveal an eta argument.
           Keep walking the original clause for recursive calls. *)
        match remaining with
        | Term.VDef (id, _)
          when id >= 0
               && core.operand_capture = None
               && (not (Eval.rewriting_active core))
               && Option.is_some (Session.datatype_of e id) ->
            (term, types, env, size, parameters)
        | _ -> (
            (* Only a function type adds parameters, and quotation keeps
               the weak head. A remaining path or datatype need not be
               normalized only to find that nothing is expanded. *)
            match Eval.force core remaining with
            | Term.VPi _ ->
                go 0
                  (Eval.eval core env (Eval.quote core size remaining))
                  types env size parameters
            | _ -> (term, types, env, size, parameters)))
    | _ -> (term, types, env, size, parameters)
  in
  (* An earlier INLINE function can duplicate an inferred argument under
     each nested lambda. Before expanding a continuation, check whether
     the body and its branch environment can reach this group. An
     incomplete probe, a possible local call or any original instance term
     still needs the ordinary walk. *)
  let boundary =
    min core.scope.completed_globals (Termination_terms.first_member functions)
  in
  (* A pattern binder may introduce a field function after the group
     starts. It cannot call the group if its entire body only projects
     the last slot through checked, earlier fields. The reference scan
     still visits every argument of the application. *)
  let projection id =
    Term.tick core;
    let entry = Term.global core id in
    let rec fields n = function
      | Term.Proj (record, slot, field)
        when n < 32 && field >= 0 && field < boundary
             && not (Term.global core field).Term.sealed -> (
          Term.tick core;
          match shapes.canonical_projection field with
          | Some (_, index) when index = slot -> fields (n + 1) record
          | _ -> false)
      | Term.Var 0 -> true
      | _ -> false
    in
    let rec tree n node =
      Term.tick core;
      match node with
      | Term.Bind rest when n < 128 -> tree (n + 1) rest
      | Term.Body (Term.Proj _ as term) when n > 0 -> fields 0 term
      | _ -> false
    in
    match entry.Term.definition with
    | Term.Function { tree = Some body; builtin = None; _ }
      when (not entry.sealed) && not (Hashtbl.mem group.component id) ->
        tree 0 body
    | _ -> false
  in
  let independent ?projection env lets term =
    core.faces.path < 0
    && core.operand_capture = None
    && (not (Eval.rewriting_active core))
    && (not
          (Termination_terms.may_reach_member ?projection core boundary env term))
    && (not (reduction.has_found term))
    && List.for_all (fun (bound, _) -> not (may_call functions bound)) lets
  in
  let earlier term =
    match Unify.application_head term with
    | Term.Def id ->
        id >= 0 && id < boundary && Session.Ids.mem e.session.inline id
    | _ -> false
  in
  (* Stop on the exact beta redex exposed by the inliner, after it has
     checked any arguments dropped by wrappers. When the body itself
     passes a continuation, substituting x can duplicate it throughout
     the rest of the chain. Instead bind this checked input as for [Bound]. *)
  let rec inline env size lets fuel term =
    if fuel = 0 then `Result term
    else
      match term with
      | Term.App (Term.Lam (binder, (Term.App (_, Term.Lam _) as body)), input)
        when binder.visibility = Term.Explicit
             && (not
                   (sized || group.guarded_group || binder.erased
                  || binder.irrelevant))
             && earlier body
             && independent ~projection env lets input ->
          Term.tick core;
          `Bind (input, body)
      | _ ->
          let next = inlined ~fuel:1 env size term in
          if next == term then `Result term
          else inline env size lets (fuel - 1) next
  in
  (* Outside size and path checking, the initial domains are used only to
     recover fields of indexed constructors. Reopen the original telescope
     on demand, before applying this branch's index refinements. *)
  let initial_type caller slot =
    let rec get remaining size =
      match remaining with
      | None -> None
      | Some type_ when size = slot -> (
          match Eval.force core type_ with
          | Term.VPi (_, domain, _) ->
              List.assoc_opt slot (remember_type size domain [])
          | _ -> None)
      | _ -> get (fst (argument remaining [] size)) (size + 1)
    in
    if slot < 0 then None
    else get (Some (Term.global core caller).Term.type_value) 0
  in
  let rec walk ~prefix ~remaining ~types caller tree env size parameters lets =
    match tree with
    | Term.Bind rest ->
        let remaining, types = argument remaining types size in
        walk ~prefix ~remaining ~types caller rest
          ({ Term.operand_raw = Term.VRigid (size, []) } :: env)
          (size + 1) (size :: parameters) lets
    | Term.Bound (term, rest) ->
        walk ~prefix ~remaining ~types caller rest
          ({ Term.operand_raw = shape env term } :: env)
          (size + 1) parameters ((term, size) :: lets)
    | Term.Unreachable | Term.Copattern _ -> ()
    | Term.Body (Term.App (_, Term.Lam _) as term)
      when earlier term && independent env lets term ->
        ()
    | Term.Body term -> (
        match inline env size lets 16 term with
        | `Bind (input, body) ->
            walk ~prefix ~remaining ~types caller (Term.Body body)
              ({ Term.operand_raw = shape env input } :: env)
              (size + 1) parameters lets
        | `Result (Term.Lam (_, body)) ->
            (* A lambda at the start of the body is one more parameter. *)
            let remaining, types = argument remaining types size in
            walk ~prefix ~remaining ~types caller (Term.Body body)
              ({ Term.operand_raw = Term.VRigid (size, []) } :: env)
              (size + 1) (size :: parameters) lets
        | `Result term ->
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
                    Term.free_in (size - 1 - level) term
                    || List.exists
                         (fun (other, at) ->
                           Term.free_in (at - 1 - level) other)
                         used
                  then (bound, level) :: used
                  else used)
                [] lets
            in
            let site =
              {
                Termination_calls.caller;
                parameters;
                env;
                size;
                guarded = true;
              }
            in
            List.iter
              (fun (bound, level) ->
                if may_call functions bound then
                  (* Agda substitutes the definition where it is used, maybe
                     in an argument, so its calls are not taken as guarded. *)
                  let env = Context.drop (size - level) env in
                  Termination_calls.inspect calls
                    { site with env; guarded = false }
                    (found_instances bound))
              used;
            Termination_calls.inspect calls site (found_instances term);
            current := no_leaf)
    | Term.Split_literal { cases; fallback; _ } ->
        (* Strings and characters have no constructor fields to descend into. *)
        Iarray.iter
          (fun (_, subtree) ->
            Term.tick core;
            walk ~prefix ~remaining ~types caller subtree env size parameters
              lets)
          cases;
        walk ~prefix ~remaining ~types caller fallback env size parameters lets
    | Term.Split { slot; data; branches; index_refinements } ->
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
                      let value = forced_shape env term in
                      { Term.operand_raw = value }
                      :: update (index + 1) tail remaining
                    else value :: update (index + 1) tail refinements
                | [] -> raise (Term.Internal "termination index refinement"))
          in
          let outer_dots = !(matrix.dot_heads) in
          let env = update 0 env refinements in
          let env =
            if refresh || refinements <> [] then
              refresh_environment core size env
            else env
          in
          walk ~prefix ~remaining ~types caller subtree env size parameters lets;
          matrix.dot_heads := outer_dots
        in
        Iarray.iteri
          (fun ordinal branch ->
            match branch with
            | None -> ()
            | Some (count, subtree) -> (
                let constructor = info.constructors.(ordinal) in
                match
                  Eval.force core
                    (Eval.force_operand core (List.nth env (size - 1 - slot)))
                with
                | Term.VRigid (variable, []) ->
                    let types, aliases =
                      if
                        sized
                        || count > 0 && info.indices > 0
                           && Option.is_some
                                (Term.constructor_info core constructor)
                                  .Term.index_fields
                      then
                        let type_ =
                          if variable < prefix then initial_type caller variable
                          else List.assoc_opt variable types
                        in
                        match type_ with
                        | Some type_ ->
                            field_types info data constructor type_ env size
                              count types
                        | None -> (types, [])
                      else (types, [])
                    in
                    (* Build the pattern with its rigid aliases in place.
                       An outer constructor will read this entire value
                       when the environment is refreshed after a split. *)
                    let fields =
                      List.init count (fun index ->
                          match List.assoc_opt (size + index) aliases with
                          | Some (Term.VRigid (prior, []) as value)
                            when prior < size ->
                              value
                          | _ -> Term.VRigid (size + index, []))
                    in
                    let value =
                      List.fold_left (Eval.apply core)
                        (Eval.eval core [] (Term.Con constructor))
                        fields
                    in
                    let extended =
                      List.fold_left
                        (fun env field -> { Term.operand_raw = field } :: env)
                        env fields
                    in
                    let total = size + count in
                    let index = total - 1 - variable in
                    let substituted =
                      List.mapi
                        (fun position current ->
                          if position = index then { Term.operand_raw = value }
                          else if sized then
                            match
                              List.assoc_opt (total - 1 - position) aliases
                            with
                            | Some alias -> { Term.operand_raw = alias }
                            | None -> current
                          else current)
                        extended
                    in
                    descend ~types ordinal subtree ~refresh:true substituted
                      total
                | Term.VCon (found, fields) when found = constructor ->
                    descend ordinal subtree ~refresh:false
                      (Eval.push_fields fields env)
                      (size + count)
                | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) -> (
                    match
                      (Session.builtin e "ZERO", Session.builtin e "SUC")
                    with
                    | Some zero, _
                      when constructor = zero && Term.natural_zero number ->
                        descend ordinal subtree ~refresh:false env size
                    | _, Some suc
                      when constructor = suc && not (Term.natural_zero number)
                      ->
                        descend ordinal subtree ~refresh:false
                          ({
                             Term.operand_raw =
                               Term.VLit (Term.natural_pred number);
                           }
                          :: env)
                          (size + 1)
                    | _ -> ())
                | _ ->
                    (* An eta-record split on a neutral value projects. *)
                    let scrutinee =
                      Eval.force_operand core (List.nth env (size - 1 - slot))
                    in
                    let fields = ref [] in
                    Array.iteri
                      (fun field projection ->
                        fields :=
                          {
                            Term.operand_raw =
                              Eval.project core scrutinee field projection;
                          }
                          :: !fields)
                      info.projections;
                    if List.length !fields = count then
                      descend ordinal subtree ~refresh:false
                        (Eval.push_fields !fields env)
                        (size + count)))
          branches
  in
  (* Keep the runtime prefix positions, but give each defined slot its
     original value in the clause telescope. For example a captured [rest]
     can be [z ∷ ys], whose fields are the remaining fresh parameters.
     Its matrix row and column above are both unknown. *)
  let start caller tree =
    let type_ = (Term.global core caller).Term.type_value in
    let capture = List.assoc_opt caller captures in
    let arity = match capture with Some xs -> Iarray.length xs | None -> 0 in
    let rec begin_at ~prefix ~remaining ~types tree env size parameters =
      match capture with
      | None ->
          walk ~prefix ~remaining ~types caller tree env size parameters []
      | Some capture when size = arity ->
          let refined =
            List.mapi
              (fun index original ->
                Term.tick core;
                match Iarray.get capture (size - 1 - index) with
                | None -> original
                | Some value ->
                    let term = Eval.quote core size value in
                    {
                      Term.operand_raw =
                        (if Session.Ids.length e.session.higher_inductive = 0
                         then shape env term
                         else forced_shape env term);
                    })
              env
          in
          walk ~prefix ~remaining ~types caller tree refined size parameters []
      | Some _ -> (
          match tree with
          | Term.Bind rest ->
              let remaining, types = argument remaining types size in
              begin_at ~prefix ~remaining ~types rest
                ({ Term.operand_raw = Term.VRigid (size, []) } :: env)
                (size + 1) (size :: parameters)
          | _ -> raise (Term.Internal "termination capture prefix"))
    in
    let ordinary () =
      begin_at ~prefix:0 ~remaining:(Some type_) ~types:[] tree [] 0 []
    in
    let limit = if Option.is_some capture then min arity 64 else 64 in
    let rec consume count = function
      | Term.Bind rest when count < limit -> consume (count + 1) rest
      | rest -> (
          match Eval.Application.telescope_body core type_ count with
          | This body ->
              Term.charge core count;
              let last = count - 1 in
              let levels = List.init last (fun i -> last - 1 - i) in
              let env =
                List.map
                  (fun i -> { Term.operand_raw = Term.VRigid (i, []) })
                  levels
              in
              let x = Term.VRigid (last, []) in
              let remaining = Some (Eval.instantiate_body core env body x) in
              begin_at ~prefix:count ~remaining ~types:[] rest
                ({ Term.operand_raw = x } :: env)
                count (last :: levels)
          | Null -> ordinary ())
    in
    if sized || core.faces.path >= 0 then ordinary () else consume 0 tree
  in
  start
