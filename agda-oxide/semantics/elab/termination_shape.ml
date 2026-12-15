module Visited = Termination_terms.Visited

type t = {
  identity : int -> Core.operand list;
  expand_meta : int -> Core.operand list -> Core.term -> Core.term or_null;
  expansion_size : Core.term -> [ `Large | `Pending | `Small ];
  canonical_projection : int -> (int * int) option;
  shape : Core.operand list -> Core.term -> Core.value;
  forced_shape : Core.operand list -> Core.term -> Core.value;
  inlined :
    ?visit_unused:(int -> Core.term -> unit) ->
    Core.operand list ->
    int ->
    Core.term ->
    Core.term;
}

let create e functions (matrix : Termination_compare.matrix) =
  let core = e.Session.core in
  let group_member, may_call = Termination_terms.(group_member, may_call) in
  let eta_contract, unfold_inline =
    Termination_inline.(eta_contract, unfold_inline)
  in
  let opaque, current, sizes =
    Termination_compare.(matrix.opaque, matrix.current, matrix.sizes)
  in
  let rec identity size =
    if size = 0 then []
    else { Core.operand_raw = Core.VRigid (size - 1, []) } :: identity (size - 1)
  in
  (* Only the group or a definition that can inline can introduce a call.
     Read back the full syntax on any possible hit, including a flexible
     head. A negative result is local to this inspection. *)
  let first_member =
    List.fold_left (fun first (id, _, _, _) -> min first id) max_int functions
  in
  let possible_call id =
    id >= first_member
    && (group_member id functions || Session.Ids.mem e.session.inline id)
  in
  (* Whether the value can reach a definition at or after the first member,
     or an unsolved metavariable, without evaluating anything. A definition
     completed before the group's first id only mentions earlier ids, so it
     cannot unfold to a possible call; evaluation rules only add those
     definitions and the arguments they are given. Every later definition
     and every unsolved metavariable counts as a possible call. The walk
     reads each solved metavariable once and stops after [scan_limit]
     nodes, answering that a call is possible. *)
  let scan_limit = 1 lsl 16 in
  let may_reach_member env term =
    let remaining = ref scan_limit and read = ref [] in
    let exception Possible in
    let step () =
      decr remaining;
      if !remaining < 0 then raise Possible
    in
    let rec value = function
      | Core.VRigid (_, spine) -> elims spine
      | Core.VFlex _ -> raise Possible
      | Core.VDef (id, spine)
      | Core.VField_transport (id, spine)
      | Core.VBlocked (id, spine, _)
      | Core.VCall (id, spine, _) ->
          if id >= first_member then raise Possible;
          step ();
          elims spine
      | Core.VCon (_, fields) ->
          step ();
          Core.iter_values core value fields
      | Core.VLam (binder, closure) ->
          step ();
          binder_terms binder;
          closure_terms closure
      | Core.VPi (binder, domain, closure) ->
          step ();
          binder_terms binder;
          value domain;
          closure_terms closure
      | Core.VSort (Core.VUniverse v | Core.VProposition v | Core.VStrict v) ->
          value v
      | Core.VLevel (_, atoms) -> List.iter (fun (atom, _) -> value atom) atoms
      | Core.VSort
          ( Core.VOmega _ | Core.VStrict_omega _ | Core.VProposition_omega _
          | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe
            )
      | Core.VLit _ ->
          ()
    and elims spine =
      List.iter
        (function
          | Core.EApp v ->
              let v = Core.force_operand core v in
              value v
          | Core.EProj _ -> ())
        spine
    and closure_terms { Core.env; body } =
      List.iter (fun cell -> value (Core.force_operand core cell)) env;
      syntax body
    and binder_terms (binder : Core.binder) =
      Option.iter syntax binder.tactic;
      match binder.transport_levels with
      | Core.Open_levels (a, b) ->
          syntax a;
          syntax b
      | Core.Unknown_levels | Core.Closed_levels _ -> ()
    and syntax term =
      step ();
      match term with
      | Core.Def id -> if id >= first_member then raise Possible
      | Core.Meta meta -> (
          match core.Core.metas.(meta).Core.solution with
          | None -> raise Possible
          | Some solution ->
              if not (List.mem meta !read) then (
                read := meta :: !read;
                value solution))
      | Core.Var _ | Core.Con _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          ()
      | Core.Lam (binder, body) ->
          binder_terms binder;
          syntax body
      | Core.Pi (binder, domain, body) ->
          binder_terms binder;
          syntax domain;
          syntax body
      | Core.App (fn, argument) ->
          syntax fn;
          syntax argument
      | Core.Proj (record, _, _) -> syntax record
      | Core.Sort (Core.Universe l | Core.Proposition l | Core.Strict l) ->
          syntax l
    in
    match
      List.iter (fun cell -> value (Core.force_operand core cell)) env;
      syntax term
    with
    | () -> false
    | exception Possible -> true
  in
  let expand_meta size env term =
    if
      core.Core.faces.path >= 0
      && core.operand_capture = None
      && (not (Core.rewriting_active core))
      && not (may_reach_member env term)
    then Null
    else
      let value = Core.eval core env term in
      if
        core.Core.faces.path >= 0
        && core.operand_capture = None
        && (not (Core.rewriting_active core))
        && not (Core.readback_may_call core size possible_call value)
      then Null
      else This (Core.quote core size value)
  in
  let expansion_size term =
    let seen = Visited.create () in
    (* A failed check stops the entire traversal, so every hit available
       to a later sibling has already been shown to be meta-free. *)
    let rec meta_free = function
      | Core.Meta _ -> false
      | Core.App (fn, argument) as term ->
          Visited.visit core seen term ~hit:true (fun () ->
              meta_free fn && meta_free argument)
          [@nontail]
      | Core.Lam (_, body) -> meta_free body
      | Core.Pi (_, domain, body) -> meta_free domain && meta_free body
      | Core.Proj (record, _, _) -> meta_free record
      | Core.Sort
          (Core.Universe level | Core.Proposition level | Core.Strict level) ->
          meta_free level
      | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          true
    in
    if not (meta_free term) then `Pending
    else if Array.length seen.entries = 0 then `Small
    else `Large
  in
  (* Keep variables, constructors, solved metas, and canonical projections.
     The opaque fallback prevents an ordinary function call such as
     [pred (suc n)] from contributing evidence about [n]. Forcing a
     coinductive value does not make it smaller, so the projections of a
     coinductive record are opaque too. *)
  let canonical_projection id =
    match Session.Ids.find_opt e.session.fields id with
    | Some (record, field) -> (
        match Session.datatype_of e record with
        | Some
            {
              Core.record = true;
              Core.defined = true;
              Core.parameters;
              Core.projections;
              Core.irrelevant;
              _;
            }
          when (not (Session.Ids.mem e.session.coinductive record))
               && field >= 0
               && field < Array.length projections
               && field < Array.length irrelevant
               && projections.(field) = id
               && not irrelevant.(field) ->
            Some (parameters, field)
        | _ -> None)
    | None -> None
  in
  let rec receiver parameters arguments =
    match (parameters, arguments) with
    | 0, record :: rest -> Some (record, rest)
    | parameters, _ :: rest when parameters > 0 ->
        Core.tick core;
        receiver (parameters - 1) rest
    | _ -> None
  in
  let rec shape env term =
    match term with
    | Core.Var index -> Core.force_operand core (List.nth env index)
    | Core.Con _ | Core.Lit _ | Core.Meta _ -> Core.eval core env term
    | Core.App _ -> (
        let head, arguments = Core.spine_view [] term in
        match head with
        | Core.Var _ | Core.Con _ -> apply_shapes env (shape env head) arguments
        | Core.Proj (record, field, projection) ->
            projected env record field projection ~canonical:false arguments
        | Core.Meta _ -> (
            match (Core.eval core [] head, arguments) with
            | Core.VLam (_, closure), first :: rest ->
                (* Substitution must preserve the solution's syntax. In
                   particular [pred (suc n)] gives no descent even when
                   inferred for an omitted argument. *)
                let depth = Core.depth core in
                Core.enter core;
                let result =
                  solution_shape env
                    ({ Core.operand_raw = shape env first } :: closure.Core.env)
                    closure.body rest
                in
                Core.restore_depth core depth;
                result
            | _ -> Core.eval core env term)
        | Core.Def id when id = sizes.successor && List.length arguments = 1 ->
            Core.apply core (Core.eval core [] head)
              (shape env (List.hd arguments))
        | Core.Def id
          when core.faces.path >= 0
               && (Core.global core id).Core.definition
                  = Core.Primitive Core.Path_apply -> (
            match arguments with
            | [ _; _; x; y; path; point ] -> (
                match shape env path with
                | Core.VCon (id, fields) -> line_shape env path point id fields
                | value -> path_field env path (shape env x) (shape env y) value
                )
            | _ -> opaque)
        | Core.Def id when Session.Ids.mem e.session.inline id ->
            look_through env term
        | Core.Def id -> (
            match canonical_projection id with
            | Some (parameters, field) -> (
                match receiver parameters arguments with
                | Some (record, rest) ->
                    projected env record field id ~canonical:true rest
                | None -> opaque)
            | None -> opaque)
        | _ -> opaque)
    | Core.Proj (record, field, projection) ->
        projected env record field projection ~canonical:false []
    | Core.Def id when Session.Ids.mem e.session.inline id ->
        look_through env term
    | Core.Lam _ -> (
        match
          eta_contract (Core.instantiate_solved core (List.length env) term)
        with
        | Core.Lam _ -> opaque
        | contracted -> shape env contracted)
    | Core.Def _ | Core.Pi _ | Core.Sort _ -> opaque
  (* Agda compares the interval of an IApply with the corresponding
     interval pattern, alongside the ordinary constructor arguments. Only
     rebuild a direct line at the same rigid coordinate as a real split.
     The coordinate contributes equality, never a decrease. *)
  and line_shape env path point constructor fields =
    match (Core.spine_view [] path, point) with
    | (Core.Con id, _), Core.Var index when id = constructor -> (
        match Core.force_operand core (List.nth env index) with
        | Core.VRigid (slot, []) as coordinate ->
            let info = Core.constructor_info core id in
            let same_line value =
              Core.tick core;
              match Core.observed core value with
              | Core.VCon
                  (other, { Core.operand_raw = Core.VRigid (i, []) } :: args)
                when other = id && i = slot ->
                  Core.charge core info.Core.fields;
                  List.compare_length_with args info.fields = 0
              | _ -> false
            in
            let leaf, _, _, _ = !current in
            Core.charge core info.fields;
            if
              Session.Ids.mem e.session.higher_inductive info.datatype
              && List.compare_length_with fields info.fields = 0
              && List.exists
                   (fun cell -> same_line (Core.force_operand core cell))
                   leaf
            then Core.VCon (id, { Core.operand_raw = coordinate } :: fields)
            else opaque
        | _ -> opaque)
    | _ -> opaque
  (* Distinguish an ordinary argument of a path-valued field from
     a previously applied interval. *)
  and path_field env syntax x y path =
    (* Recognise only ordinary applications of the original variable.
       Calls in the arguments and both endpoints are scanned separately. *)
    let rec direct p syntax spine =
      Core.tick core;
      match (syntax, spine) with
      | Core.App (fn, _), Core.EApp _ :: rest -> direct p fn rest
      | Core.Var index, [] -> (
          match Core.force_operand core (List.nth env index) with
          | Core.VRigid (k, []) -> k = p
          | _ -> false)
      | _ -> false
    in
    match (x, y, path) with
    | ( Core.VRigid (_, [ Core.EApp _ ]),
        Core.VRigid (_, [ Core.EApp _ ]),
        Core.VRigid (p, []) )
      when direct p syntax [] ->
        (* A path field [p : f a ≡ g b] applied to an interval still
           has head p. Only the surrounding constructor can justify a
           decrease. The call walk checks both endpoints and the index. *)
        Core.VRigid (p, [ Core.EApp { Core.operand_raw = opaque } ])
    | ( Core.VCon (left, xs),
        Core.VCon (right, ys),
        Core.VRigid (p, (_ :: _ as spine)) )
      when left = right && direct p syntax spine ->
        (* The two endpoints can be built with the same constructor.
           Compare the applied field with its pattern, not either endpoint.
           Extra interval arguments on a split must not count as fields. *)
        let arity = (Core.constructor_info core left).Core.fields in
        Core.charge core arity;
        if
          List.compare_length_with xs arity = 0
          && List.compare_length_with ys arity = 0
        then Core.VRigid (p, Core.EApp { Core.operand_raw = opaque } :: spine)
        else opaque
    | ( Core.VRigid (_, []),
        Core.VRigid (_, []),
        Core.VRigid (p, ([ Core.EApp _ ] as spine)) )
      when direct p syntax spine ->
        (* Agda's compareTerm' treats a variable followed by ordinary
           and interval applications as that variable. A lifted helper
           can pass [p s i] through without seeing the caller's split.
           The two applications add no descent. Only the caller's
           constructor pattern can make the field strictly smaller. *)
        Core.VRigid (p, Core.EApp { Core.operand_raw = opaque } :: spine)
    | Core.VRigid (a, []), Core.VRigid (b, []), Core.VRigid (p, spine)
      when List.for_all
             (fun elimination ->
               Core.tick core;
               match elimination with
               | Core.EApp _ -> true
               | Core.EProj _ -> false)
             spine ->
        smaller_face env ~applied:false a b p spine
    | ( Core.VRigid (a, [ Core.EApp _ ]),
        Core.VRigid (b, [ Core.EApp _ ]),
        Core.VRigid (p, ([ Core.EApp _ ] as spine)) )
      when direct p syntax spine ->
        smaller_face env ~applied:true a b p spine
    | _ -> opaque
  and smaller_face env ~applied a b p spine =
    let member slot fields =
      Core.exists_value core
        (fun field ->
          Core.tick core;
          match field with Core.VRigid (k, []) -> k = slot | _ -> false)
        fields
    in
    let contains_fields value =
      Core.tick core;
      match value with
      | Core.VCon (ctor, args) ->
          let info = Core.constructor_info core ctor in
          Session.Ids.mem e.session.higher_inductive info.Core.datatype
          &&
          let length = List.length args in
          Core.charge core length;
          let dimensions = length - info.fields in
          (* An ordinary application consumes no dimension. For
             iterated paths keep the original bound of n - 1. *)
          (if applied then dimensions = 1 || dimensions = 2
           else
             dimensions >= 2
             && List.compare_length_with spine (dimensions - 2) <= 0)
          &&
          let fields = Context.drop dimensions args in
          member p fields && member a fields && member b fields
      | _ -> false
    in
    (* Quoting an inferred argument already applied the split. Its
       calls run under an identity environment to avoid applying that
       substitution twice. Rigid levels still name the same fields
       in this leaf, including under the solution's lambdas. *)
    let leaf, size, types, _ = !current in
    (* A lifted helper takes the path and its endpoints as parameters.
       Preserve its rigid head through one or two interval applications
       only when its declared endpoints are the very same variables.
       This contributes no decrease. Its caller must still show descent. *)
    let parameter () =
      let endpoints domain =
        match Session.path_type e domain with
        | Some (_, _, Core.VRigid (x, []), Core.VRigid (y, [])) ->
            x = a && y = b
        | _ -> false
      in
      (not applied)
      &&
      match (spine, List.assoc_opt p types) with
      | [], Some domain -> endpoints domain
      | [ Core.EApp _ ], Some domain -> (
          match Session.path_type e domain with
          | Some (_, family, _, _) ->
              endpoints (Core.apply core family (Core.VRigid (size, [])))
          | _ -> false)
      | _ -> false
    in
    if
      List.exists
        (fun cell -> contains_fields (Core.force_operand core cell))
        env
      || leaf != env
         && List.exists
              (fun cell -> contains_fields (Core.force_operand core cell))
              leaf
      || parameter ()
    then Core.VRigid (p, Core.EApp { Core.operand_raw = opaque } :: spine)
    else opaque
  and solution_shape env bound body arguments =
    Core.tick core;
    match (body, arguments) with
    | Core.Lam (_, body), arg :: rest ->
        solution_shape env
          ({ Core.operand_raw = shape env arg } :: bound)
          body rest
    | _, [] -> shape bound body
    | _ -> apply_shapes env (shape bound body) arguments
  and apply_shapes env fn arguments =
    List.fold_left
      (fun fn argument -> Core.apply core fn (shape env argument))
      fn arguments
  (* An argument is compared through the functions looked through as
     INLINE, as their calls are. *)
  and look_through env term =
    let unfolded = unfold_inline e core ~kept:(fun _ _ -> false) 16 term in
    if unfolded == term then opaque else shape env unfolded
  and projected env record field projection ~canonical arguments =
    match Core.force core (shape env record) with
    | Core.VCon _ as value when arguments = [] ->
        Core.project core value field projection
    | Core.VRigid (_, []) as value
      when canonical
           ||
           match canonical_projection projection with
           | Some (_, index) -> index = field
           | None -> false ->
        (* Keep the projection and any applications on the rigid receiver.
           They never supply a decrease of their own. Do not apply a field
           selected from a constructor, which could compute an arbitrary call. *)
        apply_shapes env (Core.project core value field projection) arguments
    | _ -> opaque
  in
  (* A path can equate a point constructor with one of its fields. A
     forced occurrence of that constructor therefore gives no structural
     descent. Keep real splits and the ordinary constructors around a
     dotted higher constructor visible. *)
  let rec forced_shape env term =
    match Core.spine_view [] term with
    | Core.Con id, _
      when Session.Ids.mem e.session.higher_inductive
             (Core.constructor_info core id).Core.datatype ->
        opaque
    | ((Core.Con _ | Core.Def _) as head), arguments ->
        List.fold_left
          (fun value argument ->
            Core.tick core;
            Core.apply core value (forced_shape env argument))
          (Core.eval core env head) arguments
    | _ -> shape env term
  in
  (* Solved metavariables in an argument, such as inferred types, are read
     through before deciding whether inlining may drop the argument. *)
  let rec solved level env term =
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Meta _ | Core.App _ -> (
        match (fst (Core.spine_view [] term), term) with
        | Core.Meta meta, _ when Core.meta_solved core meta ->
            Core.quote core level (Core.eval core env term)
        | _, Core.App (fn, argument) ->
            Core.App (solved level env fn, solved level env argument)
        | _ -> term)
    | Core.Lam (binder, body) ->
        Core.Lam
          ( binder,
            solved (level + 1)
              ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
              body )
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (solved level env) binder,
            solved level env domain,
            solved (level + 1)
              ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
              body )
    | Core.Proj (record, field, projection) ->
        Core.Proj (solved level env record, field, projection)
    | Core.Sort (Core.Universe level') ->
        Core.Sort (Core.Universe (solved level env level'))
    | Core.Sort (Core.Proposition level') ->
        Core.Sort (Core.Proposition (solved level env level'))
    | Core.Sort (Core.Strict level') ->
        Core.Sort (Core.Strict (solved level env level'))
  in
  let inlined ?visit_unused env size term =
    unfold_inline ?visit_unused e core
      ~kept:(fun depth argument ->
        may_call functions argument
        &&
        let rec rigid count env =
          if count = depth then env
          else
            rigid (count + 1)
              ({ Core.operand_raw = Core.VRigid (size + count, []) } :: env)
        in
        may_call functions (solved (size + depth) (rigid 0 env) argument))
      16 term
  in
  {
    identity;
    expand_meta;
    expansion_size;
    canonical_projection;
    shape;
    forced_shape;
    inlined;
  }
