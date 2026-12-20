module Group = Termination_group
module Terms = Termination_terms

let create ?(captures = []) (e : Session.state) (group : Group.t)
    (matrix : Termination_compare.matrix) (shapes : Termination_shape.t)
    (reduction : Termination_reduction.t) =
  let core = e.core in
  let group_member = Terms.group_member in
  let functions, copatterns, leaves, guarded_group, corner =
    ( group.functions,
      group.copatterns,
      group.leaves,
      group.guarded_group,
      group.corner )
  in
  let record = matrix.record in
  let ( identity,
        expand_meta,
        expansion_size,
        canonical_projection,
        shape,
        inlined ) =
    ( shapes.identity,
      shapes.expand_meta,
      shapes.expansion_size,
      shapes.canonical_projection,
      shapes.shape,
      shapes.inlined )
  in
  let guarding, view, path_call, field_call, reduce_away, forward =
    ( reduction.guarding,
      reduction.view,
      reduction.path_call,
      reduction.field_call,
      reduction.reduce_away,
      reduction.forward )
  in
  (* A with-clause can refine a record index to a projection of another
     capture. When a call immediately splits that reconstructed record
     again, compare the fields passed to the generated helper. The parent
     call still visits every argument. Never look through a computed field
     or omit a call in a local definition or a with-expression. *)
  let forward_record caller parameters env size callee arguments =
    let opaque = matrix.opaque in
    let rec select split count values tree args =
      Term.tick core;
      match (tree, args) with
      | Term.Bind rest, arg :: args ->
          let value =
            match arg with
            | Term.Var i ->
                Term.charge core i;
                shape env arg
            | _ -> opaque
          in
          select split (count + 1) (value :: values) rest args
      | Term.Bound (term, rest), _
        when split && not (group.recursive callee count term) ->
          select split (count + 1) (opaque :: values) rest args
      | Term.Split { slot; data; branches; index_refinements = None }, _
        when (not split)
             && slot = count - 1
             && Iarray.length branches = 1
             && Session.Ids.mem e.session.inductive_records data
             && not (Term.eta_record core data) -> (
          match (values, Iarray.get branches 0) with
          | Term.VCon (id, fields) :: _, Some (arity, rest)
            when (Term.constructor_info core id).Term.datatype = data
                 && List.compare_length_with fields arity = 0
                 && List.exists
                      (fun cell ->
                        match cell.Term.operand_raw with
                        | Term.VRigid (_, [ Term.EProj _ ]) -> true
                        | _ -> false)
                      fields ->
              Term.charge core arity;
              let field cell =
                match cell.Term.operand_raw with
                | Term.VRigid (_, []) as value -> value
                | _ -> opaque
              in
              select true (count + arity)
                (List.map field fields @ values)
                rest args
          | _ -> false)
      | Term.Body body, _ when split -> (
          match Term.spine_view [] body with
          | Term.Def helper, inputs
            when Session.Ids.find_opt e.with_parents helper = Some callee
                 && Hashtbl.find_opt group.component helper
                    = Hashtbl.find_opt group.component caller
                 && not (List.exists (group.recursive callee count) inputs) ->
              let argument = function
                | Term.Var i ->
                    Term.charge core i;
                    List.nth values i
                | _ -> opaque
              in
              record
                ~corner:(corner ~guarded:false caller 0)
                caller (Lazy.force parameters) size helper
                (List.map argument inputs @ List.map (shape env) args);
              true
          | _ -> false)
      | _ -> false
    in
    List.mem_assoc caller captures
    && Session.Ids.length e.with_parents > 0
    && List.exists
         (fun (id, _, _, tree) ->
           Term.tick core;
           id = callee && select false 0 [] tree arguments)
         functions
  in
  (* [parameters] are the caller's parameter patterns as values. [guarded]
     is false in an argument of a function or a variable. One expansion
     fixes the caller and its parameter patterns. Repeated occurrences add
     the same edges only in the same environment and guarding position. *)
  let expansion = ref None in
  let rec calls ~guarded caller parameters env size term =
    match (!expansion, term) with
    | Some (scope, positive, negative), Term.App _ when env == scope ->
        let seen = if guarded then positive else negative in
        Terms.Visited.visit core seen term ~hit:() (fun () ->
            inspect ~guarded caller parameters env size term)
        [@nontail]
    | _ -> inspect ~guarded caller parameters env size term
  and inspect ~guarded caller parameters env size term =
    match field_call term with
    | Group.Field (callee, arguments, extra, rest) ->
        let visit = calls ~guarded:false caller parameters env size in
        let endpoint = boundary_calls caller parameters env size in
        List.iter
          (fun (level, family, left, right) ->
            endpoint right;
            endpoint left;
            visit family;
            visit level)
          extra;
        (* An interval application can select a non-recursive clause,
           just as an ordinary application does. Still inspect every
           argument and both endpoints for recursive calls. *)
        let discharged =
          extra <> [] && rest = []
          && Hashtbl.length copatterns = 0
          && Option.is_some (reduce_away caller callee env arguments)
        in
        (if not discharged then
           let corner = corner ~guarded caller 0 in
           List.iter
             (fun leaf ->
               record ~corner caller (Lazy.force parameters) size leaf
                 (List.map (shape env) arguments))
             (leaves callee));
        List.iter (calls ~guarded:false caller parameters env size) arguments;
        List.iter
          (function
            | Group.Apply argument ->
                calls ~guarded:false caller parameters env size argument
            | Group.Project _ -> ())
          rest
    | Group.Ordinary -> ordinary_calls ~guarded caller parameters env size term
  and boundary_calls caller parameters env size term =
    Term.tick core;
    let visit = calls ~guarded:false caller parameters env size in
    match Term.spine_view [] term with
    | Term.Con _, args ->
        List.iter (boundary_calls caller parameters env size) args
    | Term.Meta _, _ -> (
        match expand_meta size env term with
        | Null -> ()
        | This expanded when expansion_size expanded <> `Pending ->
            boundary_calls caller parameters (identity size) size expanded
        | This _ -> visit term)
    | _ -> (
        match forward caller parameters env size term with
        | Some args -> List.iter visit args
        | None -> visit term)
  and ordinary_calls ~guarded caller parameters env size term =
    (* Inlining a congruence can drop its motive, which itself
       contains recursive calls. Inspect those calls under any missing
       binders before substituting the actual path into the body. *)
    let expand term =
      if guarded_group then inlined env size term
      else if core.faces.path < 0 then
        let visit_result family =
          calls ~guarded:false caller parameters (identity size) size family
        in
        inlined ~visit_result env size term
      else
        let visit_unused depth argument =
          let rec extend n env =
            if n = depth then
              calls ~guarded:false caller parameters env (size + n) argument
            else
              extend (n + 1)
                ({ Term.operand_raw = Term.VRigid (size + n, []) } :: env)
          in
          extend 0 env
        in
        inlined ~visit_unused env size term
    in
    let unfolded =
      match term with
      | Term.App _ | Term.Def _ | Term.Meta _ -> expand term
      | _ -> term
    in
    let projected_receiver projection receiver =
      let fallback () = calls ~guarded caller parameters env size receiver in
      match Session.Ids.find_opt e.session.fields projection with
      | Some field when (not guarded_group) && Hashtbl.length copatterns > 0
        -> (
          let selected callee args =
            group_member callee functions
            && Option.is_some
                 (reduce_away ~field:(field, parameters, size) caller callee env
                    args)
          in
          let visit = calls ~guarded:false caller parameters env size in
          match Term.spine_view [] receiver with
          | Term.Def callee, args when selected callee args ->
              List.iter visit args
          | Term.Def id, [ level; family; left; right; path; point ]
            when core.faces.path >= 0
                 && (Term.global core id).Term.definition
                    = Term.Primitive Term.Path_apply -> (
              (* The interval belongs to the receiver. Check its implicit
                 arguments just as for an unprojected path application. *)
              match Term.spine_view [] path with
              | Term.Def callee, args when selected callee (args @ [ point ]) ->
                  let endpoint = boundary_calls caller parameters env size in
                  visit level;
                  visit family;
                  endpoint left;
                  endpoint right;
                  List.iter visit args;
                  visit point
              | _ -> fallback ())
          | _ -> fallback ())
      | _ -> fallback ()
    in
    let reduction = ref None in
    let reduced callee arguments =
      reduction := reduce_away caller callee env arguments;
      Option.is_some !reduction
    in
    match term with
    | _ when unfolded != term ->
        calls ~guarded caller parameters env size unfolded
    | (Term.App _ | Term.Def _ | Term.Meta _ | Term.Proj _) when guarded_group
      -> (
        let head, eliminations = view term in
        let head, eliminations =
          match path_call head eliminations [] with
          | (Term.Def callee as path), spine, (_ :: _ as extra)
            when group_member callee functions ->
              (* An interval application eliminates the path even when
                 its clauses are ordinary patterns rather than fields.
                 The implicit terms stay outside the guarded position. *)
              let visit = calls ~guarded:false caller parameters env size in
              List.iter
                (fun (level, family, left, right) ->
                  visit level;
                  visit family;
                  visit left;
                  visit right)
                extra;
              (path, spine)
          | _ -> (head, eliminations)
        in
        let arguments =
          List.filter_map
            (function
              | Group.Apply argument -> Some argument | Group.Project _ -> None)
            eliminations
        in
        match head with
        | Term.Def callee
          when group_member callee functions
               && List.for_all
                    (function
                      | Group.Apply _ -> true | Group.Project _ -> false)
                    eliminations
               && reduced callee arguments ->
            List.iter
              (fun (argument, _) ->
                calls ~guarded:false caller parameters env size argument)
              (Option.get !reduction)
        | Term.Def callee when group_member callee functions ->
            let projections =
              List.fold_left
                (fun count -> function
                  | Group.Project (record, field) when guarding record field ->
                      count + 1
                  | _ -> count)
                0 eliminations
            in
            let corner = corner ~guarded caller projections in
            let shaped = List.map (shape env) arguments in
            List.iter
              (fun leaf ->
                record ~corner caller (Lazy.force parameters) size leaf shaped)
              (leaves callee);
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | Term.Meta _ -> (
            match expand_meta size env term with
            | Null -> ()
            | This expanded when expansion_size expanded = `Pending -> ()
            | This expanded ->
                calls ~guarded caller parameters (identity size) size expanded)
        | Term.Con _ ->
            List.iter (calls ~guarded caller parameters env size) arguments
        | Term.Def _ | Term.Var _ ->
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | _ ->
            calls ~guarded:false caller parameters env size head;
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments)
    | Term.App _ | Term.Def _ | Term.Meta _ -> (
        (* Agda's guardedness: a constructor keeps it for its arguments, the
           record of a projection keeps it, and any other argument loses
           it. *)
        let head, arguments = Term.spine_view [] term in
        match head with
        | Term.Def callee
          when group_member callee functions && reduced callee arguments ->
            List.iter
              (fun (argument, direct) ->
                calls ~guarded:(guarded && direct) caller parameters env size
                  argument)
              (Option.get !reduction)
        | Term.Def callee
          when group_member callee functions
               && forward_record caller parameters env size callee arguments ->
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | Term.Def callee when group_member callee functions ->
            let corner = corner ~guarded caller 0 in
            List.iter
              (fun leaf ->
                record ~corner caller (Lazy.force parameters) size leaf
                  (List.map (shape env) arguments))
              (leaves callee);
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | Term.Meta _ -> (
            (* A solved metavariable may hide calls: inspect its value,
                   which is a term over the variables in scope. *)
            match expand_meta size env term with
            | Null -> ()
            | This expanded ->
                let extent = expansion_size expanded in
                (* Composition can infer a constructor around the endpoint
                 of a local path in a with-clause. Its readback has
                 already reduced the interval application. *)
                if extent = `Pending then ()
                else if
                  core.faces.path >= 0
                  && Session.Ids.mem e.with_parents caller
                  &&
                  match Term.spine_view [] expanded with
                  | Term.Con _, _ -> true
                  | _ -> false
                then
                  boundary_calls caller parameters (identity size) size expanded
                else if
                  extent = `Small || core.faces.path >= 0
                  || Eval.rewriting_active core
                then
                  calls ~guarded caller parameters (identity size) size expanded
                else
                  let env = identity size in
                  let old = !expansion in
                  expansion :=
                    Some (env, Terms.Visited.create (), Terms.Visited.create ());
                  Fun.protect
                    ~finally:(fun () -> expansion := old)
                    (fun () ->
                      calls ~guarded caller parameters env size expanded))
        | Term.Def id ->
            let path =
              core.faces.path >= 0
              && (Term.global core id).Term.definition
                 = Term.Primitive Term.Path_apply
            in
            let receiver =
              match canonical_projection id with
              | Some (parameters, _) -> parameters
              | None -> -1
            in
            List.iteri
              (fun index argument ->
                if path && (index = 2 || index = 3) then
                  boundary_calls caller parameters env size argument
                else if index = receiver then projected_receiver id argument
                else calls ~guarded:false caller parameters env size argument)
              arguments
        | Term.Con _ ->
            List.iter (calls ~guarded caller parameters env size) arguments
        | _ ->
            calls ~guarded:false caller parameters env size head;
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments)
    | Term.Lam (_, body) ->
        calls ~guarded caller parameters
          ({ Term.operand_raw = Term.VRigid (size, []) } :: env)
          (size + 1) body
    | Term.Pi (_, domain, body) ->
        calls ~guarded caller parameters env size domain;
        calls ~guarded caller parameters
          ({ Term.operand_raw = Term.VRigid (size, []) } :: env)
          (size + 1) body
    | Term.Proj (record, _, id) -> projected_receiver id record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        calls ~guarded:false caller parameters env size level
    | Term.Var _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
  in
  calls
