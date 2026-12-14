(* Generalizable variables. A name declared in a [variable] block may be
   used in a signature without being bound there; it becomes a hidden
   argument of what the signature declares. *)

(* Extend the context with a declaration telescope. Untyped binders get a
   metavariable type that the rest of the declaration must determine. *)
(* Generalizable variables mentioned by a signature, with the spelling of
   their first use. *)
let generalized_name e ctx bound name found =
  if List.exists (String.equal name) bound || Context.lookup ctx name >= 0 then
    found
  else
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Generalizable index; _ }
      when not (List.exists (fun (other, _) -> Int.equal index other) found) ->
        (index, name) :: found
    | _ -> found

let rec generalized e ctx bound (expr : Parse.expr) found =
  match expr.form with
  | Parse.Ident when expr.first = expr.last ->
      generalized_name e ctx bound (Session.text e expr.first) found
  | Parse.Raw_app atoms ->
      List.fold_left
        (fun found atom -> generalized e ctx bound atom found)
        found atoms
  | Parse.Paren inner
  | Parse.Braces inner
  | Parse.Double_braces inner
  | Parse.Dot inner
  | Parse.Named (_, inner) ->
      generalized e ctx bound inner found
  | Parse.Arrow (domain, codomain) ->
      generalized e ctx bound codomain (generalized e ctx bound domain found)
  | Parse.Lambda (bindings, body) | Parse.Pi (bindings, body) ->
      let bound, found =
        List.fold_left
          (fun (bound, found) (binding : Parse.binding) ->
            let found =
              match binding.type_ with
              | Some type_ -> generalized e ctx bound type_ found
              | None -> found
            in
            (List.map (Session.text e) binding.names @ bound, found))
          (bound, found) bindings
      in
      generalized e ctx bound body found
  | Parse.Do (statements, result) | Parse.Do_continuation (statements, result)
    -> (
      let bound, found =
        List.fold_left
          (fun (bound, found) -> function
            | Parse.Do_let _ -> (bound, found)
            | Parse.Do_then action ->
                let found = generalized_name e ctx bound "_>>_" found in
                (bound, generalized e ctx bound action found)
            | Parse.Do_bind { name; value; _ } ->
                let found = generalized_name e ctx bound "_>>=_" found in
                let found = generalized e ctx bound value found in
                (Session.text e name :: bound, found)
            | Parse.Do_match { value; alternatives; _ } ->
                let found = generalized_name e ctx bound "_>>=_" found in
                let found = generalized e ctx bound value found in
                let found =
                  List.fold_left
                    (fun found (clause : Parse.lam_clause) ->
                      match clause.body with
                      | Some body -> generalized e ctx bound body found
                      | None -> found)
                    found alternatives
                in
                (bound, found))
          (bound, found) statements
      in
      match result with
      | Parse.Do_result value -> generalized e ctx bound value found
      | Parse.Do_absurd { value; _ } ->
          let found = generalized_name e ctx bound "_>>=_" found in
          generalized e ctx bound value found)
  | _ -> found

(* Elaborate in the source a generalizable variable was declared in: its
   tokens, path, and scope. The state is copied for that; what the
   elaboration records in the copy is carried back, so that the obligations
   of the variable's type are settled like any other. *)
let in_source e (variable : Session.generalizable) run =
  let origin =
    {
      e with
      Session.tokens = variable.variable_tokens;
      Session.path = variable.Session.variable_path;
      Session.scope = variable.variable_scope;
      Session.constructor_obligations = [];
    }
  in
  let result = run origin in
  Metas.finish_constructor_scope origin;
  e.Session.obligations <- origin.Session.obligations;
  e.auxiliaries <- origin.auxiliaries;
  e.pending <- origin.pending;
  e.group <- origin.group;
  e.termination_captures <- origin.termination_captures;
  e.coinductive_faces <- origin.coinductive_faces;
  e.deferred <- origin.deferred;
  e.instance_obligations <- origin.instance_obligations;
  result

(* The shared tail identifies the declaration's actual slots. Reuse their
   current values, but look up names as they were at the declaration. *)
let captured_context ?(dependencies = []) e variable (ctx : Session.ctx) =
  let added = ctx.Context.level - variable.Session.variable_level in
  if
    added < 0 || Context.drop added ctx.telescope != variable.variable_telescope
  then
    Session.unsupported e variable.variable_type.first
      "a generalizable variable from a different module context";
  let newer =
    match dependencies with
    | [] -> List.init added (fun _ -> "")
    | _ ->
        let names = Array.make added "" in
        List.iter
          (fun (slot, name) -> names.(ctx.level - 1 - slot) <- name)
          dependencies;
        Array.to_list names
  in
  Context.with_names ctx (newer @ variable.variable_names)

(* A level that the type of a generalizable variable leaves open, made since
   [mark], as a metavariable over the variables of [outer] alone. One made
   under a binder of the type is first restricted to those. *)
let open_level e (outer : Session.ctx) mark obligation =
  match
    ( Core.force e.Session.core obligation.Session.obligation_meta,
      Core.force e.core obligation.obligation_type )
  with
  | Core.VFlex (meta, spine), Core.VDef (id, [])
    when meta >= mark && id = Core.level_type -> (
      if List.length spine = outer.Context.level then Some meta
      else
        let restricted = Session.eval e outer (Session.fresh_meta e outer) in
        let depth = Core.depth e.core in
        (try
           Core.equate e.core obligation.obligation_ctx.level
             obligation.obligation_meta restricted
         with Core.Mismatch -> Core.restore_depth e.core depth);
        match
          ( Core.force e.core restricted,
            Core.force e.core obligation.obligation_meta )
        with
        | Core.VFlex (fresh, _), Core.VFlex (found, _)
          when Int.equal fresh found ->
            Some fresh
        | _ -> None)
  | _ -> None

let rec spine term arguments =
  match term with
  | Core.App (fn, argument) -> spine fn (argument :: arguments)
  | head -> (head, arguments)

(* Put variables for the metavariables [metas], the first outermost, into a
   term that moves under one new binder for each of them. A metavariable is
   applied to the [arity] variables in scope where it was made; the variable
   stands for that application. A slot that a split defined is not one of
   them ([Context.meta_term]), so [arity] counts the bound slots. *)
let abstract_metas ?(depth = 0) ~arity metas term =
  let count = List.length metas in
  let rec position meta index = function
    | [] -> None
    | other :: rest ->
        if Int.equal other meta then Some index
        else position meta (index + 1) rest
  in
  let rec go depth term =
    match term with
    | Core.Var index ->
        if index >= depth then Core.Var (index + count) else term
    | Core.Def _ | Core.Con _ | Core.Lit _ -> term
    | Core.Meta _ | Core.App _ -> (
        let head, arguments = spine term [] in
        let apply head arguments =
          List.fold_left
            (fun fn argument -> Core.App (fn, go depth argument))
            head arguments
        in
        match head with
        | Core.Meta meta -> (
            match position meta 0 metas with
            | Some index when List.length arguments >= arity ->
                apply
                  (Core.Var (depth + count - 1 - index))
                  (Context.drop arity arguments)
            | _ -> apply head arguments)
        | _ -> apply (go depth head) arguments)
    | Core.Lam (binder, body) -> Core.Lam (binder, go (depth + 1) body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Core.Proj (record, field, projection) ->
        Core.Proj (go depth record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (go depth level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (go depth level))
    | Core.Sort (Core.Strict level) -> Core.Sort (Core.Strict (go depth level))
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
  in
  go depth term

(* A term with the metavariables that are solved replaced by what they were
   solved to. Only what stands under such a metavariable is normalized. *)
let zonk ?(quote = Core.quote) e (ctx : Session.ctx) term =
  let core = e.Session.core in
  let rec go level env term =
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _ -> term
    | Core.Meta _ | Core.App _ -> (
        match (fst (spine term []), term) with
        | Core.Meta meta, _ when Core.meta_solved core meta ->
            quote core level (Core.eval core env term)
        | _, Core.App (fn, argument) ->
            Core.App (go level env fn, go level env argument)
        | _ -> term)
    | Core.Lam (binder, body) ->
        Core.Lam
          ( binder,
            go (level + 1)
              ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
              body )
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (go level env) binder,
            go level env domain,
            go (level + 1)
              ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
              body )
    | Core.Proj (record, field, projection) ->
        Core.Proj (go level env record, field, projection)
    | Core.Sort (Core.Universe inner) ->
        Core.Sort (Core.Universe (go level env inner))
    | Core.Sort (Core.Proposition inner) ->
        Core.Sort (Core.Proposition (go level env inner))
    | Core.Sort (Core.Strict inner) ->
        Core.Sort (Core.Strict (go level env inner))
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
  in
  go ctx.Context.level ctx.env term

(* The first application of an unsolved metavariable that [wanted] accepts,
   and how many binders it stands under. *)
let find_meta e wanted term =
  let rec go depth term =
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        None
    | Core.Meta _ | Core.App _ -> (
        let head, arguments = spine term [] in
        match head with
        | Core.Meta meta
          when (not (Core.meta_solved e.Session.core meta)) && wanted meta ->
            Some (meta, term, depth)
        | _ ->
            List.fold_left
              (fun found argument ->
                match found with None -> go depth argument | found -> found)
              (match head with Core.Meta _ -> None | head -> go depth head)
              arguments)
    | Core.Lam (_, body) -> go (depth + 1) body
    | Core.Pi (_, domain, body) -> (
        match go depth domain with
        | None -> go (depth + 1) body
        | found -> found)
    | Core.Proj (record, _, _) -> go depth record
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        go depth level
  in
  go 0 term

(* Other metavariables that a signature leaves open, such as the level in
   [… → Set _], are solved later by the clauses, and their solutions may
   need the generalized arguments. Each is replaced by a new metavariable
   that takes those as well. A hole inherited from a forward declaration
   must retain its own telescope, including when it has been pruned. *)
let rescope e (ctx : Session.ctx) ~mark generalized term =
  let core = e.Session.core in
  let outer meta =
    Core.eval core ctx.Context.env (Context.meta_term ctx meta)
  in
  let arguments =
    List.rev_map
      (fun meta -> Core.EApp { Core.operand_raw = outer meta })
      generalized
  in
  let rec go seen term =
    let term = zonk ~quote:Core.quote_signature e ctx term in
    match
      find_meta e
        (fun meta ->
          Core.meta_birth core meta >= mark
          && (not (List.mem meta generalized))
          && (not (List.mem meta seen))
          && not (Core.meta_frozen core meta))
        term
    with
    | None -> term
    | Some (meta, occurrence, depth) -> (
        let level = ctx.level + depth in
        let env =
          List.init depth (fun index ->
              { Core.operand_raw = Core.VRigid (level - 1 - index, []) })
          @ ctx.env
        in
        match Core.eval core env occurrence with
        | Core.VFlex (found, spine) when Int.equal found meta -> (
            let origin = Core.origin core in
            Core.set_origin core (Core.meta_origin core meta);
            let wider = Core.fresh_meta core in
            if Core.default_level_arity core meta >= 0 then
              Core.mark_default_level core wider
                (List.length arguments + List.length spine);
            Core.set_origin core origin;
            let saved = Core.depth core in
            try
              Core.equate core level
                (Core.VFlex (meta, spine))
                (Core.VFlex (wider, arguments @ spine));
              go (wider :: meta :: seen) term
            with Core.Mismatch ->
              Core.restore_depth core saved;
              go (wider :: meta :: seen) term)
        | _ -> go (meta :: seen) term)
  in
  go [] term

(* Each index can enter the frontier once. The heap capacity is therefore
   the number of variables, and its operations need no additional storage. *)
let[@zero_alloc] rec heap_push (heap @ local) slot (index : int) =
  let parent = (slot - 1) / 2 in
  if slot > 0 && heap.(parent) < index then (
    heap.(slot) <- heap.(parent);
    heap_push heap parent index)
  else heap.(slot) <- index

let[@zero_alloc] rec heap_sink (heap @ local) size (last : int) slot =
  let left = (2 * slot) + 1 in
  if left >= size then heap.(slot) <- last
  else
    let right = left + 1 in
    let child =
      if right < size && heap.(right) > heap.(left) then right else left
    in
    if heap.(child) <= last then heap.(slot) <- last
    else (
      heap.(slot) <- heap.(child);
      heap_sink heap size last child)

let[@zero_alloc] heap_pop (heap @ local) size =
  let first : int = heap.(0) in
  heap_sink heap size heap.(size) 0;
  first

(* Quote each variable's type once and collect its dependencies. Creation
   order is already valid unless a type mentions itself or a later variable.
   Otherwise build the telescope from the end. A late dependency moves
   before its first user without moving an unrelated binder ahead of that
   user. The last binder is the latest one with no remaining users. *)
let order_variables e ctx token variables =
  match variables with
  | [] | [ _ ] -> variables
  | _ ->
      let entries = Array.of_list variables in
      let count = Array.length entries in
      let positions = Hashtbl.create count in
      Array.iteri
        (fun index (meta, _, _) -> Hashtbl.add positions meta index)
        entries;
      let dependencies = Array.make count [] in
      let users = Array.make count 0 in
      let seen = Array.make count (-1) in
      let already_ordered = ref true in
      let rec visit owner term =
        Core.tick e.Session.core;
        match term with
        | Core.Meta meta -> (
            match Hashtbl.find_opt positions meta with
            | Some dependency when seen.(dependency) <> owner ->
                seen.(dependency) <- owner;
                dependencies.(owner) <- dependency :: dependencies.(owner);
                users.(dependency) <- users.(dependency) + 1;
                if dependency >= owner then already_ordered := false
            | _ -> ())
        | Core.App (left, right) | Core.Pi (_, left, right) ->
            visit owner left;
            visit owner right
        | Core.Lam (_, body)
        | Core.Proj (body, _, _)
        | Core.Sort
            (Core.Universe body | Core.Proposition body | Core.Strict body) ->
            visit owner body
        | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
        | Core.Sort
            ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
            | Core.Interval_universe | Core.Level_universe | Core.Size_universe
              ) ->
            ()
      in
      Array.iteri
        (fun index (_, _, type_) -> visit index (Session.quote e ctx type_))
        entries;
      if !already_ordered then variables
      else
        let ready = Array.make count 0 in
        let size = ref 0 in
        let push index =
          heap_push ready !size index;
          incr size
        in
        Array.iteri (fun index count -> if count = 0 then push index) users;
        let remaining = ref count in
        let ordered = ref [] in
        while !size > 0 do
          Core.tick e.core;
          decr size;
          let index = heap_pop ready !size in
          decr remaining;
          ordered := entries.(index) :: !ordered;
          List.iter
            (fun dependency ->
              Core.tick e.core;
              users.(dependency) <- users.(dependency) - 1;
              if users.(dependency) = 0 then push dependency)
            dependencies.(index)
        done;
        if !remaining <> 0 then
          Session.fail e token "cyclic generalization dependency";
        !ordered

(* The unsolved metavariables of [term], each once, in order. *)
let open_metas e term =
  let rec go found term =
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        found
    | Core.Meta meta ->
        if Core.meta_solved e.Session.core meta || List.mem meta found then
          found
        else meta :: found
    | Core.App (left, right) | Core.Pi (_, left, right) ->
        go (go found left) right
    | Core.Lam (_, body)
    | Core.Proj (body, _, _)
    | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body)
      ->
        go found body
  in
  List.rev (go [] term)

let bound_arity (ctx : Session.ctx) =
  List.fold_left
    (fun count bound -> if bound then count + 1 else count)
    0 ctx.Context.bound

(* A variable solved to a term with open metavariables passes them on, as
   in Agda: in [Any P ⊆ Any Q] with [Q : Pred V q], [V] becomes [Key × V′]
   for the implicit [V′] of [Any], which is generalized as well. Only a
   metavariable made for this signature over its context alone and of a
   known type is taken, with the metavariables its type leaves open. *)
let inherit_dependencies e (ctx : Session.ctx) (g : Session.generalization)
    parent metas =
  let known meta =
    List.exists (fun (other, _, _) -> Int.equal other meta) g.Session.created
  in
  (* A metavariable made under binders of the signature is pruned to one
     over the context when a variable is solved; its type then must not
     mention those binders either. *)
  let rec mentions_inner inner depth = function
    | Core.Var index -> index >= depth && index - depth < inner
    | Core.Def _ | Core.Con _ | Core.Lit _ | Core.Meta _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        false
    | Core.App (left, right) ->
        mentions_inner inner depth left || mentions_inner inner depth right
    | Core.Pi (_, domain, body) ->
        mentions_inner inner depth domain
        || mentions_inner inner (depth + 1) body
    | Core.Lam (_, body) -> mentions_inner inner (depth + 1) body
    | Core.Proj (body, _, _)
    | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body)
      ->
        mentions_inner inner depth body
  in
  (* In [cong f eq], solving the type of [f] prunes the implicit
     codomain to the outer scope. Its universe level was also inserted
     under [eq] and must follow the codomain out. Only restrict an
     actual level argument, never an arbitrary level expression. *)
  let restrict_sort type_ =
    match Core.force e.Session.core type_ with
    | Core.VSort (Core.VUniverse value) -> (
        match Core.force e.core value with
        | Core.VFlex (level, _) when level >= g.mark ->
            ignore
              (List.find_map
                 (fun obligation ->
                   Core.tick e.core;
                   match
                     Core.force e.core obligation.Session.obligation_meta
                   with
                   | Core.VFlex (found, _) when found = level ->
                       open_level e ctx g.mark obligation
                   | _ -> None)
                 e.obligations)
        | _ -> ())
    | _ -> ()
  in
  (* A split can define some slots of the captured context. Accept a
     shorter spine only for the same slots, outside any new binder. *)
  let same_scope (origin : Session.ctx) spine =
    let arity = List.length spine in
    arity = ctx.level
    || origin.level = ctx.level && origin.bound == ctx.bound
       && arity = bound_arity ctx
  in
  let type_of meta =
    List.find_map
      (fun obligation ->
        let level = obligation.Session.obligation_ctx.level in
        match Core.force e.core obligation.obligation_meta with
        | Core.VFlex (found, spine)
          when Int.equal found meta && level >= ctx.Context.level
               && same_scope obligation.obligation_ctx spine ->
            if level > ctx.level then restrict_sort obligation.obligation_type;
            if
              not
                (mentions_inner (level - ctx.level) 0
                   (Core.quote e.core level obligation.obligation_type))
            then Some obligation.obligation_type
            else None
        | _ -> None)
      e.obligations
  in
  (* Agda names the [k]th of them after the variable: [xs.n.1]. *)
  let rec take parent count = function
    | [] -> ()
    | meta :: rest when meta < g.mark || known meta -> take parent count rest
    | meta :: rest -> (
        match type_of meta with
        | None -> take parent count rest
        | Some type_
          when !(e.size_constraints) <> []
               && Option.is_some (Sizes.size_type e type_)
               && Sizes.constrained e meta ->
            take parent count rest
        | Some type_ ->
            let name = parent ^ "." ^ string_of_int (count + 1) in
            Core.keep_meta e.core meta;
            Session.Ids.replace e.session.kept_types meta (ctx.level, type_);
            Session.Ids.replace e.session.meta_names meta name;
            g.created <- (meta, name, type_) :: g.created;
            take name 0 (open_metas e (Session.quote e ctx type_));
            take parent (count + 1) rest)
  in
  (* A solved variable can reveal several indices in a different order
     from the applications that introduced them. Generalize the inherited
     indices by creation order before sorting their type dependencies. *)
  match metas with
  | [] | [ _ ] -> take parent 0 metas
  | _ -> take parent 0 (List.sort Int.compare metas)

let inherit_open_metas e (ctx : Session.ctx) (g : Session.generalization) =
  let created = g.Session.created in
  List.iter
    (fun (meta, name, _) ->
      if Core.meta_solved e.Session.core meta then
        inherit_dependencies e ctx g name
          (open_metas e (zonk e ctx (Context.meta_term ctx meta))))
    (List.rev g.created);
  (* Knowing the inherited codomain's sort can now determine the level
     of the whole function type. Do this before freezing the variables. *)
  if g.created != created then Metas.settle e

let binder_for g meta name =
  match List.assoc_opt meta g.Session.annotated_variables with
  | Some binder -> { binder with Core.name }
  | None -> { (Core.explicit name) with Core.visibility = Core.Implicit }

let open_variables e g =
  List.filter
    (fun (meta, _, _) -> not (Core.meta_solved e.Session.core meta))
    (List.rev g.Session.created)

let telescope e ctx g variables metas term =
  let arity = bound_arity ctx in
  let rec binders earlier = function
    | [] -> []
    | (meta, name, type_) :: rest ->
        ( binder_for g meta name,
          abstract_metas ~arity (List.rev earlier) (Session.quote e ctx type_)
        )
        :: binders (meta :: earlier) rest
  in
  List.fold_right
    (fun (binder, type_) body -> Core.Pi (binder, type_, body))
    (binders [] variables)
    (abstract_metas ~arity metas term)

(* The signature cannot abstract occurrences hidden behind a fresh
   helper definition. Give that definition its own parameters between
   the section and the local binders, leaving the actual metas visible at
   its call site. Do not freeze them until the whole signature is checked. *)
let signature_scope e (ctx : Session.ctx) (g : Session.generalization) =
  (* Implicit levels in the checked argument may still be aliases of a
     variable's level. Resolve those before replacing metas by binders. *)
  Metas.settle e;
  inherit_open_metas e g.Session.outer g;
  let variables = order_variables e g.outer g.token (open_variables e g) in
  let metas = List.map (fun (meta, _, _) -> meta) variables in
  let close_type type_ =
    Context.close_above g.outer.level ctx type_
    |> zonk e g.outer
    |> telescope e g.outer g variables metas
    |> Context.close g.outer
  in
  let arity = bound_arity g.outer in
  let abstract inner term =
    let level = ctx.Context.level + inner in
    let env =
      if inner = 0 then ctx.env
      else (
        Core.charge e.Session.core inner;
        let rec extend env i =
          if i = level then env
          else extend ({ Core.operand_raw = Core.VRigid (i, []) } :: env) (i + 1)
        in
        extend ctx.env ctx.level)
    in
    abstract_metas ~depth:(level - g.outer.level) ~arity metas
      (zonk e { ctx with Context.level; Context.env } term)
  in
  let arguments =
    List.map
      (fun meta ->
        Session.quote e ctx
          (Session.eval e g.outer (Context.meta_term g.outer meta)))
      metas
  in
  (abstract, close_type, arguments)

let capture_signature e ctx g body =
  let abstract, close_type, arguments = signature_scope e ctx g in
  (abstract 0 body, close_type, arguments)

(* Make hidden arguments of the metavariables for generalizable variables
   that the signature left unsolved, in the order they were made: a variable
   after the variables its type mentions. *)
let generalize_variables e (ctx : Session.ctx) (g : Session.generalization) term
    =
  let variables = open_variables e g in
  (* A variable written in the signature can be solved to the instance
     made for another variable's type, as [K] to [q.K] when [q : K ⇨ K′]
     comes first. The argument keeps the written name, as in Agda, so that
     [{K = K}] still names it. *)
  let dependency name = String.contains name '.' in
  let variables =
    List.map
      (fun ((meta, name, type_) as variable) ->
        if not (dependency name) then variable
        else
          match
            List.find_opt
              (fun (other, written, _) ->
                (not (dependency written))
                && Core.meta_solved e.Session.core other
                &&
                match
                  Core.force e.core
                    (Session.eval e ctx (Context.meta_term ctx other))
                with
                | Core.VFlex (found, _) -> Int.equal found meta
                | _ -> false)
              g.Session.created
          with
          | Some (_, written, _) -> (meta, written, type_)
          | None -> variable)
      variables
  in
  match variables with
  | [] -> (term, 0)
  | _ ->
      (* As upstream's [computeGeneralization], a metavariable made for a
         variable's type that a postponed equation mentions is not
         generalized at first: once the variables stand for bound ones,
         the equation may solve it, as [pr.xs := xs] from
         [fresh _ R pr.x pr.xs = fresh _ R x xs]. *)
      let constrained =
        List.concat_map
          (fun (equation : Core.postponed) ->
            Core.tick e.core;
            let side value =
              open_metas e (Core.quote e.core equation.Core.level value)
            in
            side equation.left @ side equation.right)
          (Core.postponed e.core)
      in
      let held, variables =
        List.partition
          (fun (meta, name, _) -> dependency name && List.mem meta constrained)
          variables
      in
      (* These metavariables now stand for universally quantified arguments.
         Their applications can determine the remaining indices before those
         metavariables are moved into the generalized telescope. *)
      List.iter (fun (meta, _, _) -> Core.freeze_meta e.core meta) variables;
      if Core.postponed e.core <> [] then
        Metas.finish_declaration ~defer:true e (Core.meta_count e.core);
      let held =
        List.filter
          (fun (meta, _, _) -> not (Core.meta_solved e.core meta))
          held
      in
      List.iter (fun (meta, _, _) -> Core.freeze_meta e.core meta) held;
      (* A written family P must remain a parameter. In [p : P a]
         compared with [f x], solving [P] to [λ _ → f.P x] would
         silently replace a family by one fixed fibre. Inspect only a
         direct application at an outer argument. An eta expansion
         [λ a → f.P a] still passes its own bound variable. *)
      let fixed_fibre closure =
        let st = e.core in
        let arg = Core.VRigid (ctx.level, []) in
        match Core.force st (Core.instantiate st closure arg) with
        | Core.VFlex (h, Core.EApp index :: args)
          when st.metas.(h).kept
               && Core.full_context ctx.level (Core.observed_spine st args) -> (
            let index = Core.force_operand e.Session.core index in
            match Core.force st index with
            | Core.VFlex (n, spine) ->
                st.metas.(n).kept
                && Core.full_context ctx.level (Core.observed_spine st spine)
            | _ -> false)
        | _ -> false
      in
      (* A written variable may be assigned to an implicit dependency.
         Two different written variables cannot use the same generalized
         argument. Check only assignments after settling the signature. *)
      List.iter
        (fun (index, value, _) ->
          Core.tick e.core;
          match value with
          | Core.VFlex (m, _) when Core.meta_solved e.core m -> (
              match Core.force e.core value with
              | Core.VFlex (h, args)
                when Core.full_context ctx.level
                       (Core.observed_spine e.core args) ->
                  List.iter
                    (fun (other, alias, _) ->
                      Core.tick e.core;
                      if index <> other then
                        match Core.force e.core alias with
                        | Core.VFlex (n, args)
                          when h = n
                               && Core.full_context ctx.level
                                    (Core.observed_spine e.core args) ->
                            Session.fail e g.token
                              "distinct generalized variables cannot be \
                               identified"
                        | _ -> ())
                    g.instances
              | Core.VLam (binder, closure)
                when (not (binder.erased || binder.irrelevant))
                     && fixed_fibre closure ->
                  Session.fail e g.token
                    "a generalized family cannot be fixed at a single index"
              | _ -> ())
          | _ -> ())
        g.instances;
      let variables = order_variables e ctx g.token (variables @ held) in
      let metas = List.map (fun (meta, _, _) -> meta) variables in
      (* A relevant instance argument that waited for the variables is
         searched for now that they stand for bound ones, before the other
         open metavariables take them as arguments. *)
      let waiting =
        List.filter
          (fun obligation ->
            obligation.Session.instance_deferred && obligation.instance_relevant
            && Metas.instance_meta obligation >= g.mark)
          e.instance_obligations
      in
      if waiting <> [] then (
        e.session.bound_generalized <-
          List.map
            (fun (meta, name, _) ->
              let level, type_ = Session.Ids.find e.session.kept_types meta in
              (meta, level, type_, binder_for g meta name))
            variables;
        Fun.protect
          ~finally:(fun () -> e.session.bound_generalized <- [])
          (fun () ->
            List.iter
              (fun obligation ->
                if List.memq obligation e.instance_obligations then
                  if Instances.resolve_obligation e ~final:false obligation then
                    e.instance_obligations <-
                      List.filter (( != ) obligation) e.instance_obligations)
              waiting));
      let term = rescope e ctx ~mark:g.mark metas term in
      (telescope e ctx g variables metas term, List.length variables)

let generalize e ctx g term =
  inherit_open_metas e ctx g;
  generalize_variables e ctx g term

let variable_parameters e (g : Session.generalization) mark name term =
  (* A level that the type leaves open, as in [Whatever : Set _], is
     generalized with the variable. *)
  List.iter
    (fun obligation ->
      match open_level e g.Session.outer mark obligation with
      | Some meta
        when not
               (List.exists
                  (fun (other, _, _) -> Int.equal other meta)
                  g.created) ->
          let type_ = Core.VDef (Core.level_type, []) in
          Core.keep_meta e.Session.core meta;
          Session.Ids.replace e.session.kept_types meta (g.outer.level, type_);
          Session.Ids.replace e.session.meta_names meta (name ^ ".ℓ");
          g.created <- (meta, name ^ ".ℓ", type_) :: g.created
      | _ -> ())
    (List.rev e.obligations);
  (* In [variable v : V _ _], insert the open parameters before
     [v] and before any independent variable encountered later. *)
  if Core.meta_count e.core > mark then
    inherit_dependencies e g.outer g name (open_metas e (zonk e g.outer term))

let variable_spelling aliases index variable =
  Option.value (List.assoc_opt index aliases) ~default:variable.Session.variable

(* The metavariable that stands for a generalizable variable in the
   signature being elaborated. The variables its type mentions are made for
   it alone, and named after it. *)
let instance e index =
  match e.Session.generalizing with
  | None -> raise (Core.Internal "no signature is being generalized")
  | Some g -> (
      match
        List.find_opt
          (fun (other, _, _) -> Int.equal other index)
          g.Session.instances
      with
      | Some (_, meta, type_) -> (meta, type_)
      | None ->
          let variable = e.session.generalizables.(index) in
          let name =
            if g.owner = "" then
              variable_spelling g.telescope_aliases index variable
            else g.owner ^ "." ^ variable.Session.variable
          in
          let instances = g.instances and owner = g.owner in
          g.instances <- [];
          g.owner <- name;
          let mark = Core.meta_count e.core in
          (* Settle only what the variable's type leaves. An implicit
             argument made earlier in the signature may be solved by this
             variable; expanding it first would solve the variable to a
             record of unrelated field metavariables. *)
          let outer_obligations = e.obligations in
          e.obligations <- [];
          let term =
            in_source e variable (fun origin ->
                let captured = captured_context origin variable g.outer in
                fst
                  (Expression.check_type origin captured variable.variable_type))
          in
          g.instances <- instances;
          g.owner <- owner;
          (* Keep the open parameters of [x : D _] before settling its
             obligations. The record index may still unify with a written
             variable [c] in [T {c} x]. Eta expansion would replace [c]
             with independent field arguments and lose its binder name. *)
          variable_parameters e g mark name term;
          Metas.settle e;
          e.obligations <- e.obligations @ outer_obligations;
          let type_ = Session.eval e g.outer term in
          Core.set_origin e.core g.token;
          let meta =
            Session.eval e g.outer (Metas.typed_meta e g.outer g.token type_)
          in
          (match meta with
          | Core.VFlex (id, _) ->
              Core.keep_meta e.core id;
              Session.Ids.replace e.session.kept_types id (g.outer.level, type_);
              Session.Ids.replace e.session.meta_names id name;
              g.created <- (id, name, type_) :: g.created;
              let binder = variable.variable_binder in
              if
                binder.Core.erased || binder.irrelevant
                || binder.visibility = Core.Instance
              then
                g.annotated_variables <- (id, binder) :: g.annotated_variables
          | _ -> raise (Core.Internal "a generalizable variable's metavariable"));
          g.instances <- (index, meta, type_) :: g.instances;
          (meta, type_))

let new_scope ?(telescope_aliases = []) ~mark outer token =
  {
    Session.outer;
    Session.token;
    Session.mark;
    Session.instances = [];
    Session.telescope_aliases;
    Session.created = [];
    Session.annotated_variables = [];
    Session.owner = "";
    Session.captured_references = None;
  }

let written_variable e (g : Session.generalization) meta =
  List.exists
    (fun (_, value, _) ->
      Core.tick e.Session.core;
      match Core.force e.core value with
      | Core.VFlex (written, _) -> meta = written
      | _ -> false)
    g.Session.instances

(* A constructor result can determine a dependency of a variable's type.
   In [c : D A] with [A : Set ℓ], the omitted parameter of [D] fixes
   [A.ℓ] before it becomes a separate field. A variable written in the
   signature stays rigid here, including when solved to a dependency.
   The complete result check still runs after generalization. *)
let constrain_constructor e (ctx : Session.ctx) (g : Session.generalization) id
    term =
  let dependency meta =
    List.exists
      (fun (other, _, _) ->
        Core.tick e.Session.core;
        other = meta)
      g.Session.created
    && not (written_variable e g meta)
  in
  (* A record parameter may have expanded to a constructor before
     generalization. Its fields can include both inherited indices and
     ordinary implicits. Do not solve the fields of a written variable. *)
  let inferred_record level head value =
    match
      Session.datatype_of e (Session.constructor_of e head).Core.datatype
    with
    | Some { Core.record = true; eta = true; defined = true; _ } ->
        let fields = open_metas e (Core.quote e.core level value) in
        let written (_, variable, _) =
          Core.tick e.core;
          match Core.force e.core variable with
          | Core.VFlex (meta, _) -> Core.contains e.core meta fields
          | Core.VCon _ as record ->
              List.exists
                (fun h -> Core.contains e.core h fields)
                (open_metas e (Session.quote e ctx record))
          | _ -> false
        in
        List.exists dependency fields && not (List.exists written g.instances)
    | _ -> false
  in
  (* An implicit result parameter may have been created under a local
     binder and then weakened under more fields. Its original arguments
     are still variables, with gaps for inaccessible binders. *)
  let weakened spine =
    List.compare_length_with spine ctx.level > 0
    && List.for_all
         (function
           | Core.EApp { operand_raw = Core.VRigid (_, []); _ } ->
               Core.tick e.core;
               true
           | _ -> false)
         (Core.observed_spine e.core spine)
  in
  (* Even without local fields an omitted parameter can block a family
     such as [T (allowed ?v)]. Fix it before the index in a generalized
     witness [p : T _] becomes a separate rigid field. *)
  let fresh_parameter meta spine =
    Core.postponed e.core <> []
    && Core.meta_birth e.core meta >= g.mark
    && (Core.full_context ctx.level (Core.observed_spine e.core spine)
       || weakened spine)
    && not (written_variable e g meta)
  in
  let rec result level value =
    Core.tick e.core;
    match Core.force e.core value with
    | Core.VPi (_, _, body) ->
        result (level + 1)
          (Core.instantiate e.core body (Core.VRigid (level, [])))
    | Core.VDef (target, spine) when target = id ->
        List.iteri
          (fun slot argument ->
            if slot < ctx.Context.level then
              let inferred =
                match Core.force e.core argument with
                | Core.VFlex (meta, spine) ->
                    dependency meta || fresh_parameter meta spine
                | Core.VCon (head, _) as record ->
                    inferred_record level head record
                | _ -> false
              in
              if inferred then
                ignore
                  (Core.try_equate e.core level argument
                     (Context.slot_value e.Session.core ctx slot)))
          (Session.arguments_of_spine e spine)
    | _ -> ()
  in
  (* Each named instance contributed one entry. Only dependencies can
     have contributed any more. *)
  if ctx.level > 0 && List.compare_lengths g.created g.instances > 0 then
    result ctx.level (Session.eval e ctx term)

(* Overloaded points and untyped endpoint fields can both leave the
   carrier of a path constructor open. Use the declared parameters to
   constrain a fresh carrier. Datatypes still checks the full
   result, endpoints and positivity after generalization. *)
let constrain_path_carrier e (ctx : Session.ctx) g first id term =
  let rec result level value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VPi (_, _, closure) ->
        result (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | other -> (
        match Session.path_type e other with
        | None -> ()
        | Some (_, family, _, _) -> (
            match
              Core.force e.core
                (Core.apply e.core family (Core.VRigid (level, [])))
            with
            | Core.VFlex (meta, _) as carrier
              when meta >= first && not (written_variable e g meta) ->
                let target =
                  Core.VDef
                    (id, List.map (fun cell -> Core.EApp cell) ctx.Context.env)
                in
                ignore (Core.try_equate e.core (level + 1) carrier target)
            | nested when Option.is_some (Session.path_type e nested) ->
                (* An overloaded line inside a square waits for the
                   innermost path's carrier, under both coordinates. *)
                result (level + 1) nested
            | _ -> ()))
  in
  match Session.datatype_of e id with
  | Some info when info.Core.indices = 0 && info.parameters = ctx.level ->
      result ctx.level (Session.eval e ctx term)
  | _ -> ()

(* Elaborate a signature in the section context and return its type over that
   context. The generalizable variables it mentions are metavariables while
   it is elaborated; those that are left become hidden arguments. *)
(* A type signature is checked in compile-time mode, except, without K, the
   type of a constructor or a field ([compile_time] false). *)
let signature ?(sorts = false) ?(compile_time = true) ?variable ?constructor e
    (ctx : Session.ctx) (type_ : Parse.expr) =
  let enclosing = e.Session.generalizing in
  let g = new_scope ~mark:(Core.meta_count e.core) ctx type_.first in
  e.generalizing <- Some g;
  (* [sorts]: the sort of the type is wanted, as for a record's field. *)
  let unused = e.sorts_unused in
  e.sorts_unused <- not sorts;
  let constructors = e.constructor_obligations in
  let instances = e.instance_obligations in
  let first = Core.meta_count e.core in
  let term, sort =
    Session.erased_position e compile_time (fun () ->
        Expression.check_type e ctx type_)
  in
  e.sorts_unused <- unused;
  if e.constructor_obligations == constructors then Metas.settle e;
  (match constructor with
  | Some id
    when Core.meta_count e.core > first && Options.cubical e.options = `Full ->
      constrain_path_carrier e ctx g first id term
  | _ -> ());
  (* A later argument may have removed a dependency that made an earlier
     equation wait. Retry it while the generalized metas are still writable. *)
  if
    e.constructor_obligations != constructors
    || e.instance_obligations != instances
    || Core.postponed e.core <> []
  then Metas.finish_declaration ~defer:true e (Core.meta_count e.core);
  (* Agda searches for an instance argument that still waits once the
     generalizable variables are bound, as [computeGeneralization] runs
     under [postponeInstanceConstraints]. *)
  e.instance_obligations <-
    List.map
      (fun obligation ->
        if
          Metas.instance_meta obligation >= first
          && not obligation.Session.instance_deferred
        then { obligation with Session.instance_deferred = true }
        else obligation)
      e.instance_obligations;
  e.generalizing <- enclosing;
  Option.iter (fun name -> variable_parameters e g first name term) variable;
  (* In [subst (λ z → x ≡ z → z ≡ x) xy id xy], the type of an endpoint
     [y : A] can become [A : Set (?ℓ Γ y)]. The pending [?ℓ Γ z = ?ℓ Γ y]
     already implies independence from the lambda variable [z]. Restrict
     only that local level before ordering the telescope, then retry the
     original constraints. Other holes keep their declared scope. *)
  let st = e.core in
  (if
     g.created <> []
     && Core.postponed st <> []
     && st.operand_capture = None
     && not (Core.rewriting_active st)
   then
     let outer value =
       match Core.force st value with
       | Core.VFlex (m, args)
         when Core.full_context ctx.level (Core.observed_spine st args) ->
           Some m
       | _ -> None
     in
     let kept_type h =
       if h < first || not st.metas.(h).kept then None
       else
         match Session.Ids.find_opt e.session.kept_types h with
         | Some (level, ty) when level = ctx.level -> Some (Core.force st ty)
         | _ -> None
     in
     let cycle m endpoint =
       match kept_type endpoint with
       | Some (Core.VFlex (carrier, args))
         when Core.full_context ctx.level (Core.observed_spine st args) -> (
           match kept_type carrier with
           | Some (Core.VSort (Core.VUniverse level)) -> (
               match Core.force st level with
               | Core.VFlex (h, Core.EApp arg :: rest)
                 when h = m
                      && Core.full_context ctx.level
                           (Core.observed_spine st rest) ->
                   let arg = Core.force_operand e.Session.core arg in
                   outer arg = Some endpoint
               | _ -> false)
           | _ -> false)
       | _ -> false
     in
     (* A solved dependency may stand for a written variable, but two
       different written variables must still be independent. *)
     let rec distinct seen = function
       | [] -> true
       | (_, value, _) :: rest -> (
           Core.tick st;
           match outer value with
           | Some h when not (Core.contains st h seen) ->
               distinct (h :: seen) rest
           | _ -> false)
     in
     let restrict m x y =
       match (Core.force st x, outer y) with
       | Core.VRigid (z, []), Some endpoint
         when z >= ctx.level && cycle m endpoint ->
           distinct [] g.instances
           && List.exists
                (fun o ->
                  Core.tick st;
                  match o.Session.obligation_meta with
                  | Core.VFlex (h, spine)
                    when h = m
                         && o.obligation_ctx.level = ctx.level + 1
                         && Core.full_context (ctx.level + 1)
                              (Core.observed_spine st spine) ->
                      Option.is_some (open_level e ctx first o)
                  | _ -> false)
                e.obligations
       | _ -> false
     in
     let resolve (q : Core.postponed) =
       Core.tick st;
       (not q.guarded)
       &&
       match (Core.force st q.left, Core.force st q.right) with
       | Core.VFlex (m, Core.EApp x :: xs), Core.VFlex (n, Core.EApp y :: ys)
         when m = n && m >= first
              && Core.meta_birth st m >= first
              && (not (st.metas.(m).kept || Core.meta_frozen st m))
              && (not (Core.contains st m st.preserved_meta_scopes))
              && Core.full_context ctx.level (Core.observed_spine st xs)
              && Core.full_context ctx.level (Core.observed_spine st ys) ->
           let x = Core.force_operand e.Session.core x in
           let y = Core.force_operand e.Session.core y in
           restrict m x y || restrict m y x
       | _ -> false
     in
     if
       List.fold_left
         (fun changed q -> resolve q || changed)
         false (Core.postponed st)
     then Metas.finish_declaration ~defer:true e (Core.meta_count st));
  (* A solved dependency can expose a fresh index. In [W (lam t)] the
     type of [t] fixes its length to [suc ?n]. Inherit [?n] before the
     constructor target fixes it to the parameter of [W]. *)
  inherit_open_metas e ctx g;
  Option.iter
    (fun id ->
      let solved = Core.solved_count st in
      constrain_constructor e ctx g id term;
      if Core.solved_count st > solved && Core.postponed st <> [] then
        Metas.finish_declaration ~defer:true e (Core.meta_count st))
    constructor;
  let term, count = generalize_variables e ctx g term in
  (term, sort, count)
