module Visited = Termination_terms.Visited

type t = {
  identity : int -> Term.operand list;
  expand_meta : int -> Term.operand list -> Term.term -> Term.term or_null;
  expansion_size : Term.term -> [ `Large | `Pending | `Small ];
  canonical_projection : int -> (int * int) option;
  shape : Term.operand list -> Term.term -> Term.value;
  forced_shape : Term.operand list -> Term.term -> Term.value;
  inlined :
    ?visit_unused:(int -> Term.term -> unit) ->
    Term.operand list ->
    int ->
    Term.term ->
    Term.term;
}

let create e functions (matrix : Termination_compare.matrix) =
  let core = e.Session.core in
  let group_member, may_call = Termination_terms.(group_member, may_call) in
  let eta_contract, unfold_inline =
    Termination_inline.(eta_contract, unfold_inline)
  in
  let opaque, current, sizes = (matrix.opaque, matrix.current, matrix.sizes) in
  let rec identity size =
    if size = 0 then []
    else { Term.operand_raw = Term.VRigid (size - 1, []) } :: identity (size - 1)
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
      | Term.VRigid (_, spine) -> elims spine
      | Term.VFlex _ -> raise Possible
      | Term.VDef (id, spine)
      | Term.VField_transport (id, spine)
      | Term.VBlocked (id, spine, _)
      | Term.VCall (id, spine, _) ->
          if id >= first_member then raise Possible;
          step ();
          elims spine
      | Term.VCon (_, fields) ->
          step ();
          Eval.iter_values core value fields
      | Term.VLam (binder, closure) ->
          step ();
          binder_terms binder;
          closure_terms closure
      | Term.VPi (binder, domain, closure) ->
          step ();
          binder_terms binder;
          value domain;
          closure_terms closure
      | Term.VSort (Term.VUniverse v | Term.VProposition v | Term.VStrict v) ->
          value v
      | Term.VLevel (_, atoms) -> List.iter (fun (atom, _) -> value atom) atoms
      | Term.VSort
          ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
          | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
            )
      | Term.VLit _ ->
          ()
    and elims spine =
      List.iter
        (function
          | Term.EApp v ->
              let v = Eval.force_operand core v in
              value v
          | Term.EProj _ -> ())
        spine
    and closure_terms { Term.env; body } =
      List.iter (fun cell -> value (Eval.force_operand core cell)) env;
      syntax body
    and binder_terms (binder : Term.binder) =
      Option.iter syntax binder.tactic;
      match binder.transport_levels with
      | Term.Open_levels (a, b) ->
          syntax a;
          syntax b
      | Term.Unknown_levels | Term.Closed_levels _ -> ()
    and syntax term =
      step ();
      match term with
      | Term.Def id -> if id >= first_member then raise Possible
      | Term.Meta meta -> (
          match core.Term.metas.(meta).Term.solution with
          | None -> raise Possible
          | Some solution ->
              if not (List.mem meta !read) then (
                read := meta :: !read;
                value solution))
      | Term.Var _ | Term.Con _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          ()
      | Term.Lam (binder, body) ->
          binder_terms binder;
          syntax body
      | Term.Pi (binder, domain, body) ->
          binder_terms binder;
          syntax domain;
          syntax body
      | Term.App (fn, argument) ->
          syntax fn;
          syntax argument
      | Term.Proj (record, _, _) -> syntax record
      | Term.Sort (Term.Universe l | Term.Proposition l | Term.Strict l) ->
          syntax l
    in
    match
      List.iter (fun cell -> value (Eval.force_operand core cell)) env;
      syntax term
    with
    | () -> false
    | exception Possible -> true
  in
  let expand_meta size env term =
    if
      core.Term.faces.path >= 0
      && core.operand_capture = None
      && (not (Eval.rewriting_active core))
      && not (may_reach_member env term)
    then Null
    else
      let value = Eval.eval core env term in
      if
        core.Term.faces.path >= 0
        && core.operand_capture = None
        && (not (Eval.rewriting_active core))
        && not (Eval.readback_may_call core size possible_call value)
      then Null
      else This (Eval.quote core size value)
  in
  let expansion_size term =
    let seen = Visited.create () in
    (* A failed check stops the entire traversal, so every hit available
       to a later sibling has already been shown to be meta-free. *)
    let rec meta_free = function
      | Term.Meta _ -> false
      | Term.App (fn, argument) as term ->
          Visited.visit core seen term ~hit:true (fun () ->
              meta_free fn && meta_free argument)
          [@nontail]
      | Term.Lam (_, body) -> meta_free body
      | Term.Pi (_, domain, body) -> meta_free domain && meta_free body
      | Term.Proj (record, _, _) -> meta_free record
      | Term.Sort
          (Term.Universe level | Term.Proposition level | Term.Strict level) ->
          meta_free level
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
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
              Term.record = true;
              Term.defined = true;
              Term.parameters;
              Term.projections;
              Term.irrelevant;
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
  (* Section applications can copy a field before a local open binds its
     receiver. Every intervening copy must still expect that same field's
     receiver. Stop at any earlier binding or abstract boundary. *)
  let rec forwards_field field id =
    if id = field then true
    else if
      id < 0 || (Term.global core id).Term.sealed
      || Session.Ids.mem e.session.bound_copies id
    then false
    else
      match Session.projection_site e id with
      | Some (origin, _) when origin = field ->
          Term.tick core;
          let source = Session.copied_from e.session id in
          source < id && forwards_field field source
      | _ -> false
  in
  let rec receiver parameters arguments =
    match (parameters, arguments) with
    | 0, record :: rest -> Some (record, rest)
    | parameters, _ :: rest when parameters > 0 ->
        Term.tick core;
        receiver (parameters - 1) rest
    | _ -> None
  in
  let rec shape env term =
    match term with
    | Term.Var index -> Eval.force_operand core (List.nth env index)
    | Term.Con _ | Term.Lit _ | Term.Meta _ -> Eval.eval core env term
    | Term.App _ -> (
        let head, arguments = Term.spine_view [] term in
        match head with
        | Term.Var _ | Term.Con _ -> apply_shapes env (shape env head) arguments
        | Term.Proj (record, field, projection) ->
            projected env record field projection ~canonical:false arguments
        | Term.Meta _ -> (
            match (Eval.eval core [] head, arguments) with
            | Term.VLam (_, closure), first :: rest ->
                (* Substitution must preserve the solution's syntax. In
                   particular [pred (suc n)] gives no descent even when
                   inferred for an omitted argument. *)
                let depth = Term.depth core in
                Term.enter core;
                let result =
                  solution_shape env
                    ({ Term.operand_raw = shape env first } :: closure.Term.env)
                    closure.body rest
                in
                Term.restore_depth core depth;
                result
            | _ -> Eval.eval core env term)
        | Term.Def id when id = sizes.successor && List.length arguments = 1 ->
            Eval.apply core (Eval.eval core [] head)
              (shape env (List.hd arguments))
        | Term.Def id
          when core.faces.path >= 0
               && (Term.global core id).Term.definition
                  = Term.Primitive Term.Path_apply -> (
            match arguments with
            | [ _; _; x; y; path; point ] -> (
                match shape env path with
                | Term.VCon (id, fields) -> line_shape env path point id fields
                | value -> path_field env path (shape env x) (shape env y) value
                )
            | _ -> opaque)
        | Term.Def id when Session.Ids.mem e.session.inline id ->
            look_through env term
        | Term.Def id when Session.Ids.mem e.session.bound_copies id ->
            opened_field env id arguments
        | Term.Def id -> (
            match canonical_projection id with
            | Some (parameters, field) -> (
                match receiver parameters arguments with
                | Some (record, rest) ->
                    projected env record field id ~canonical:true rest
                | None -> opaque)
            | None -> opaque)
        | _ -> opaque)
    | Term.Proj (record, field, projection) ->
        projected env record field projection ~canonical:false []
    | Term.Def id when Session.Ids.mem e.session.inline id ->
        look_through env term
    | Term.Lam _ -> (
        match
          eta_contract (Unify.instantiate_solved core (List.length env) term)
        with
        | Term.Lam _ -> opaque
        | contracted -> shape env contracted)
    | Term.Def _ | Term.Pi _ | Term.Sort _ -> opaque
  (* Agda compares the interval of an IApply with the corresponding
     interval pattern, alongside the ordinary constructor arguments. Only
     rebuild a direct line at the same rigid coordinate as a real split.
     The coordinate contributes equality, never a decrease. *)
  and line_shape env path point constructor fields =
    match (Term.spine_view [] path, point) with
    | (Term.Con id, _), Term.Var index when id = constructor -> (
        match Eval.force_operand core (List.nth env index) with
        | Term.VRigid (slot, []) as coordinate ->
            let info = Term.constructor_info core id in
            let same_line value =
              Term.tick core;
              match Eval.observed core value with
              | Term.VCon
                  (other, { Term.operand_raw = Term.VRigid (i, []) } :: args)
                when other = id && i = slot ->
                  Term.charge core info.Term.fields;
                  List.compare_length_with args info.fields = 0
              | _ -> false
            in
            let leaf, _, _, _ = !current in
            Term.charge core info.fields;
            if
              Session.Ids.mem e.session.higher_inductive info.datatype
              && List.compare_length_with fields info.fields = 0
              && List.exists
                   (fun cell -> same_line (Eval.force_operand core cell))
                   leaf
            then Term.VCon (id, { Term.operand_raw = coordinate } :: fields)
            else opaque
        | _ -> opaque)
    | _ -> opaque
  (* Distinguish an ordinary argument of a path-valued field from
     a previously applied interval. *)
  and path_field env syntax x y path =
    (* Recognise only ordinary applications of the original variable.
       Calls in the arguments and both endpoints are scanned separately. *)
    let rec direct p syntax spine =
      Term.tick core;
      match (syntax, spine) with
      | Term.App (fn, _), Term.EApp _ :: rest -> direct p fn rest
      | Term.Var index, [] -> (
          match Eval.force_operand core (List.nth env index) with
          | Term.VRigid (k, []) -> k = p
          | _ -> false)
      | _ -> false
    in
    match (x, y, path) with
    | ( Term.VRigid (_, [ Term.EApp _ ]),
        Term.VRigid (_, [ Term.EApp _ ]),
        Term.VRigid (p, []) )
      when direct p syntax [] ->
        (* A path field [p : f a ≡ g b] applied to an interval still
           has head p. Only the surrounding constructor can justify a
           decrease. The call walk checks both endpoints and the index. *)
        Term.VRigid (p, [ Term.EApp { Term.operand_raw = opaque } ])
    | ( Term.VCon (left, xs),
        Term.VCon (right, ys),
        Term.VRigid (p, (_ :: _ as spine)) )
      when left = right && direct p syntax spine ->
        (* The two endpoints can be built with the same constructor.
           Compare the applied field with its pattern, not either endpoint.
           Extra interval arguments on a split must not count as fields. *)
        let arity = (Term.constructor_info core left).Term.fields in
        Term.charge core arity;
        if
          List.compare_length_with xs arity = 0
          && List.compare_length_with ys arity = 0
        then Term.VRigid (p, Term.EApp { Term.operand_raw = opaque } :: spine)
        else opaque
    | ( Term.VRigid (_, []),
        Term.VRigid (_, []),
        Term.VRigid (p, ([ Term.EApp _ ] as spine)) )
      when direct p syntax spine ->
        (* Agda's compareTerm' treats a variable followed by ordinary
           and interval applications as that variable. A lifted helper
           can pass [p s i] through without seeing the caller's split.
           The two applications add no descent. Only the caller's
           constructor pattern can make the field strictly smaller. *)
        Term.VRigid (p, Term.EApp { Term.operand_raw = opaque } :: spine)
    | Term.VRigid (a, []), Term.VRigid (b, []), Term.VRigid (p, spine)
      when List.for_all
             (fun elimination ->
               Term.tick core;
               match elimination with
               | Term.EApp _ -> true
               | Term.EProj _ -> false)
             spine ->
        smaller_face env ~applied:false a b p spine
    | ( Term.VRigid (a, [ Term.EApp _ ]),
        Term.VRigid (b, [ Term.EApp _ ]),
        Term.VRigid (p, ([ Term.EApp _ ] as spine)) )
      when direct p syntax spine ->
        smaller_face env ~applied:true a b p spine
    | _ -> opaque
  and smaller_face env ~applied a b p spine =
    let member slot fields =
      Eval.exists_value core
        (fun field ->
          Term.tick core;
          match field with Term.VRigid (k, []) -> k = slot | _ -> false)
        fields
    in
    let contains_fields value =
      Term.tick core;
      match value with
      | Term.VCon (ctor, args) ->
          let info = Term.constructor_info core ctor in
          Session.Ids.mem e.session.higher_inductive info.Term.datatype
          &&
          let length = List.length args in
          Term.charge core length;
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
        | Some (_, _, Term.VRigid (x, []), Term.VRigid (y, [])) ->
            x = a && y = b
        | _ -> false
      in
      (not applied)
      &&
      match (spine, List.assoc_opt p types) with
      | [], Some domain -> endpoints domain
      | [ Term.EApp _ ], Some domain -> (
          match Session.path_type e domain with
          | Some (_, family, _, _) ->
              endpoints (Eval.apply core family (Term.VRigid (size, [])))
          | _ -> false)
      | _ -> false
    in
    if
      List.exists
        (fun cell -> contains_fields (Eval.force_operand core cell))
        env
      || leaf != env
         && List.exists
              (fun cell -> contains_fields (Eval.force_operand core cell))
              leaf
      || parameter ()
    then Term.VRigid (p, Term.EApp { Term.operand_raw = opaque } :: spine)
    else opaque
  and solution_shape env bound body arguments =
    Term.tick core;
    match (body, arguments) with
    | Term.Lam (_, body), arg :: rest ->
        solution_shape env
          ({ Term.operand_raw = shape env arg } :: bound)
          body rest
    | _, [] -> shape bound body
    | _ -> apply_shapes env (shape bound body) arguments
  and apply_shapes env fn arguments =
    List.fold_left
      (fun fn argument -> Eval.apply core fn (shape env argument))
      fn arguments
  (* An argument is compared through the functions looked through as
     INLINE, as their calls are. *)
  and look_through env term =
    let unfolded = unfold_inline e core ~kept:(fun _ _ -> false) 16 term in
    if unfolded == term then opaque else shape env unfolded
  (* [open R x] closes each field over the local telescope. Its recorded
     receiver can precede other captures. Only carry the rigid receiver
     through verified field copies. Neither the projection nor applying its
     result counts as a decrease. *)
  and opened_field env id arguments =
    let width = Session.Ids.find e.session.bound_copies id in
    match Session.projection_site e id with
    | Some (field, position)
      when position >= 0 && position < width
           && (not (Term.global core id).Term.sealed)
           && forwards_field field (Session.copied_from e.session id)
           && List.compare_length_with arguments width >= 0 -> (
        match canonical_projection field with
        | None -> opaque
        | Some (_, index) ->
            let record = List.nth arguments position in
            rigid_field env record index field width arguments)
    | _ -> opaque
  and rigid_field env record index field width arguments =
    match Eval.force core (shape env record) with
    | Term.VRigid (_, []) as value ->
        apply_shapes env
          (Eval.project core value index field)
          (Context.drop width arguments)
    | _ -> opaque
  and projected env record field projection ~canonical arguments =
    match Eval.force core (shape env record) with
    | Term.VCon _ as value when arguments = [] ->
        Eval.project core value field projection
    | Term.VRigid (_, []) as value
      when canonical
           ||
           match canonical_projection projection with
           | Some (_, index) -> index = field
           | None -> false ->
        (* Keep the projection and any applications on the rigid receiver.
           They never supply a decrease of their own. Do not apply a field
           selected from a constructor, which could compute an arbitrary call. *)
        apply_shapes env (Eval.project core value field projection) arguments
    | _ -> opaque
  in
  (* A path can equate a point constructor with one of its fields. A
     forced occurrence of that constructor therefore gives no structural
     descent. Keep real splits and the ordinary constructors around a
     dotted higher constructor visible. *)
  let rec forced_shape env term =
    match Term.spine_view [] term with
    | Term.Con id, _
      when Session.Ids.mem e.session.higher_inductive
             (Term.constructor_info core id).Term.datatype ->
        opaque
    | ((Term.Con _ | Term.Def _) as head), arguments ->
        List.fold_left
          (fun value argument ->
            Term.tick core;
            Eval.apply core value (forced_shape env argument))
          (Eval.eval core env head) arguments
    | _ -> shape env term
  in
  (* Solved metavariables in an argument, such as inferred types, are read
     through before deciding whether inlining may drop the argument. *)
  let rec solved level env term =
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Meta _ | Term.App _ -> (
        match (fst (Term.spine_view [] term), term) with
        | Term.Meta meta, _ when Term.meta_solved core meta ->
            Eval.quote core level (Eval.eval core env term)
        | _, Term.App (fn, argument) ->
            Term.App (solved level env fn, solved level env argument)
        | _ -> term)
    | Term.Lam (binder, body) ->
        Term.Lam
          ( binder,
            solved (level + 1)
              ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
              body )
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (solved level env) binder,
            solved level env domain,
            solved (level + 1)
              ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
              body )
    | Term.Proj (record, field, projection) ->
        Term.Proj (solved level env record, field, projection)
    | Term.Sort (Term.Universe level') ->
        Term.Sort (Term.Universe (solved level env level'))
    | Term.Sort (Term.Proposition level') ->
        Term.Sort (Term.Proposition (solved level env level'))
    | Term.Sort (Term.Strict level') ->
        Term.Sort (Term.Strict (solved level env level'))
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
              ({ Term.operand_raw = Term.VRigid (size + count, []) } :: env)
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
