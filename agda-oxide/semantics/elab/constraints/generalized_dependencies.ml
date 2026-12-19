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
  | Parse.Arrow (domain, codomain) | Parse.Erased_arrow (_, domain, codomain) ->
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
  let added = ctx.level - variable.Session.variable_level in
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
    ( Eval.force e.Session.core obligation.Session.obligation_meta,
      Eval.force e.core obligation.obligation_type )
  with
  | Term.VFlex (meta, spine), Term.VDef (id, [])
    when meta >= mark && id = Term.level_type -> (
      if List.length spine = outer.level then Some (meta, outer.level)
      else
        let restricted = Session.eval e outer (Session.fresh_meta e outer) in
        let depth = Term.depth e.core in
        (try
           Unify.equate e.core obligation.obligation_ctx.level
             obligation.obligation_meta restricted
         with Term.Mismatch -> Term.restore_depth e.core depth);
        match
          ( Eval.force e.core restricted,
            Eval.force e.core obligation.obligation_meta )
        with
        | Term.VFlex (fresh, spine), Term.VFlex (found, _)
          when Int.equal fresh found ->
            Some (fresh, List.length spine)
        | _ -> None)
  | _ -> None

let spine term arguments = Term.spine_view arguments term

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
    | Term.Var index ->
        if index >= depth then Term.Var (index + count) else term
    | Term.Def _ | Term.Con _ | Term.Lit _ -> term
    | Term.Meta _ | Term.App _ -> (
        let head, arguments = spine term [] in
        let apply head arguments =
          List.fold_left
            (fun fn argument -> Term.App (fn, go depth argument))
            head arguments
        in
        match head with
        | Term.Meta meta -> (
            match position meta 0 metas with
            | Some index when List.length arguments >= arity ->
                apply
                  (Term.Var (depth + count - 1 - index))
                  (Context.drop arity arguments)
            | _ -> apply head arguments)
        | _ -> apply (go depth head) arguments)
    | Term.Lam (binder, body) -> Term.Lam (binder, go (depth + 1) body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Term.Proj (record, field, projection) ->
        Term.Proj (go depth record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (go depth level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (go depth level))
    | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (go depth level))
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
  in
  go depth term

(* A term with the metavariables that are solved replaced by what they were
   solved to. Only what stands under such a metavariable is normalized. *)
let zonk ?(quote = Eval.quote) e (ctx : Session.ctx) term =
  let core = e.Session.core in
  let rec solved_receiver = function
    | Term.App (fn, _) ->
        Term.tick core;
        solved_receiver fn
    | Term.Meta meta -> Term.meta_solved core meta
    | _ -> false
  in
  let rec go level env term =
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ -> term
    | Term.Meta _ | Term.App _ -> (
        match (fst (spine term []), term) with
        | Term.Meta meta, _ when Term.meta_solved core meta ->
            quote core level (Eval.eval core env term)
        | _, Term.App (fn, argument) ->
            Term.App (go level env fn, go level env argument)
        | _ -> term)
    | Term.Lam (binder, body) ->
        Term.Lam
          ( binder,
            go (level + 1)
              ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
              body )
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go level env) binder,
            go level env domain,
            go (level + 1)
              ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
              body )
    | Term.Proj (record, _, _) when solved_receiver record ->
        (* Read the field together with its solved receiver. Reading
           only the receiver can strand a projection on a constructor
           whose erased parameters cannot be inferred in isolation. *)
        Term.tick core;
        quote core level (Eval.eval core env term)
    | Term.Proj (record, field, projection) ->
        Term.Proj (go level env record, field, projection)
    | Term.Sort (Term.Universe inner) ->
        Term.Sort (Term.Universe (go level env inner))
    | Term.Sort (Term.Proposition inner) ->
        Term.Sort (Term.Proposition (go level env inner))
    | Term.Sort (Term.Strict inner) ->
        Term.Sort (Term.Strict (go level env inner))
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
  in
  go ctx.level ctx.env term

(* The first application of an unsolved metavariable that [wanted] accepts,
   and how many binders it stands under. *)
let find_meta ?(charge = false) e wanted term =
  let rec go depth term =
    if charge then Term.tick e.Session.core;
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        None
    | Term.Meta _ | Term.App _ -> (
        let head, arguments = spine term [] in
        match head with
        | Term.Meta meta
          when (not (Term.meta_solved e.Session.core meta))
               && wanted meta depth arguments ->
            Some (meta, term, depth, arguments)
        | _ ->
            List.fold_left
              (fun found argument ->
                match found with None -> go depth argument | found -> found)
              (match head with Term.Meta _ -> None | head -> go depth head)
              arguments)
    | Term.Lam (_, body) -> go (depth + 1) body
    | Term.Pi (_, domain, body) -> (
        match go depth domain with
        | None -> go (depth + 1) body
        | found -> found)
    | Term.Proj (record, _, _) -> go depth record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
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
  let outer meta = Eval.eval core ctx.env (Context.meta_term ctx meta) in
  let arguments =
    List.rev_map
      (fun meta -> Term.EApp { Term.operand_raw = outer meta })
      generalized
  in
  let rec context_arguments previous = function
    | [] -> true
    | Term.Var variable :: rest when variable < previous ->
        context_arguments variable rest
    | _ -> false
  in
  let rec go seen term =
    let term = zonk ~quote:Eval.quote_for_split e ctx term in
    match
      find_meta e
        (fun meta _ _ ->
          Term.meta_birth core meta >= mark
          && (not (List.mem meta generalized))
          && (not (List.mem meta seen))
          && not (Term.meta_frozen core meta))
        term
    with
    | None -> term
    | Some (meta, occurrence, depth, supplied) -> (
        let occurrence, depth =
          if context_arguments (ctx.level + depth) supplied then
            (occurrence, depth)
          else
            (* A family can first occur at a repeated argument. Reuse an
               occurrence on distinct variables, including an application
               with fewer arguments that still represents the family. *)
            let arity = List.length supplied in
            match
              find_meta ~charge:true e
                (fun other depth args ->
                  other = meta
                  && List.length args <= arity
                  && context_arguments (ctx.level + depth) args)
                term
            with
            | Some (_, occurrence, depth, _) -> (occurrence, depth)
            | None -> (occurrence, depth)
        in
        let level = ctx.level + depth in
        let env =
          List.init depth (fun index ->
              { Term.operand_raw = Term.VRigid (level - 1 - index, []) })
          @ ctx.env
        in
        match Eval.eval core env occurrence with
        | Term.VFlex (found, spine) when Int.equal found meta -> (
            let origin = Term.origin core in
            Term.set_origin core (Term.meta_origin core meta);
            let wider = Term.fresh_meta core in
            if Unify.default_level_arity core meta >= 0 then
              Term.mark_default_level core wider
                (List.length arguments + List.length spine);
            Term.set_origin core origin;
            let saved = Term.depth core in
            try
              Unify.equate core level
                (Term.VFlex (meta, spine))
                (Term.VFlex (wider, arguments @ spine));
              go (wider :: meta :: seen) term
            with Term.Mismatch ->
              Term.restore_depth core saved;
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
        Term.tick e.Session.core;
        match term with
        | Term.Meta meta -> (
            match Hashtbl.find_opt positions meta with
            | Some dependency when seen.(dependency) <> owner ->
                seen.(dependency) <- owner;
                dependencies.(owner) <- dependency :: dependencies.(owner);
                users.(dependency) <- users.(dependency) + 1;
                if dependency >= owner then already_ordered := false
            | _ -> ())
        | Term.App (left, right) | Term.Pi (_, left, right) ->
            visit owner left;
            visit owner right
        | Term.Lam (_, body)
        | Term.Proj (body, _, _)
        | Term.Sort
            (Term.Universe body | Term.Proposition body | Term.Strict body) ->
            visit owner body
        | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
        | Term.Sort
            ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
            | Term.Interval_universe | Term.Level_universe | Term.Size_universe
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
          Term.tick e.core;
          decr size;
          let index = heap_pop ready !size in
          decr remaining;
          ordered := entries.(index) :: !ordered;
          List.iter
            (fun dependency ->
              Term.tick e.core;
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
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
    | Term.Meta meta ->
        if Term.meta_solved e.Session.core meta || List.mem meta found then
          found
        else meta :: found
    | Term.App (left, right) | Term.Pi (_, left, right) ->
        go (go found left) right
    | Term.Lam (_, body)
    | Term.Proj (body, _, _)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        go found body
  in
  List.rev (go [] term)

let bound_arity (ctx : Session.ctx) =
  List.fold_left
    (fun count bound -> if bound then count + 1 else count)
    0 ctx.bound

(* A variable solved to a term with open metavariables passes them on, as
   in Agda: in [Any P ⊆ Any Q] with [Q : Pred V q], [V] becomes [Key × V′]
   for the implicit [V′] of [Any], which is generalized as well. Only a
   metavariable made for this signature over its context alone and of a
   known type is taken, with the metavariables its type leaves open. *)
let inherit_dependencies e (ctx : Session.ctx) (g : Session.generalization)
    parent metas =
  let known meta =
    List.exists (fun (other, _, _) -> Int.equal other meta) g.created
  in
  (* A metavariable made under binders of the signature is pruned to one
     over the context when a variable is solved; its type then must not
     mention those binders either. *)
  let rec mentions_inner inner depth = function
    | Term.Var index -> index >= depth && index - depth < inner
    | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        false
    | Term.App (left, right) ->
        mentions_inner inner depth left || mentions_inner inner depth right
    | Term.Pi (_, domain, body) ->
        mentions_inner inner depth domain
        || mentions_inner inner (depth + 1) body
    | Term.Lam (_, body) -> mentions_inner inner (depth + 1) body
    | Term.Proj (body, _, _)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        mentions_inner inner depth body
  in
  (* In [cong f eq], solving the type of [f] prunes the implicit
     codomain to the outer scope. Its universe level was also inserted
     under [eq] and must follow the codomain out. Only restrict an
     actual level argument, never an arbitrary level expression. *)
  let restrict_sort type_ =
    match Eval.force e.Session.core type_ with
    | Term.VSort (Term.VUniverse value) -> (
        match Eval.force e.core value with
        | Term.VFlex (level, _) when level >= g.mark ->
            ignore
              (List.find_map
                 (fun obligation ->
                   Term.tick e.core;
                   match
                     Eval.force e.core obligation.Session.obligation_meta
                   with
                   | Term.VFlex (found, _) when found = level ->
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
        match Eval.force e.core obligation.obligation_meta with
        | Term.VFlex (found, spine)
          when Int.equal found meta && level >= ctx.level
               && same_scope obligation.obligation_ctx spine ->
            if level > ctx.level then restrict_sort obligation.obligation_type;
            if
              not
                (mentions_inner (level - ctx.level) 0
                   (Eval.quote e.core level obligation.obligation_type))
            then (
              (* Aliasing an implicit carrier also links its universe. *)
              Metas.link_outer_sort e ctx g.token meta spine
                obligation.obligation_type;
              Some (List.length spine, obligation.obligation_type))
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
        | Some (_, type_)
          when !(e.size_constraints) <> []
               && Option.is_some (Sizes.size_type e type_)
               && Sizes.constrained e meta ->
            take parent count rest
        | Some (arity, type_) ->
            let name = parent ^ "." ^ string_of_int (count + 1) in
            Session.keep_meta_type e meta ~level:ctx.level ~arity type_;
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

(* A written variable cannot specialize to a data constructor. Record
   constructors may represent eta expansion. In a constructor signature,
   a fresh field is also distinct from every parameter. *)
let check_written_variables e ~constructor (g : Session.generalization) =
  List.iter
    (fun (_, value, _) ->
      Term.tick e.Session.core;
      match Eval.force e.core value with
      | Term.VCon (id, _) -> (
          match
            Session.datatype_of e (Session.constructor_of e id).Term.datatype
          with
          | Some { Term.record = false; _ } ->
              Session.fail e g.token
                "a generalized variable cannot be fixed to a data constructor"
          | _ -> ())
      | Term.VRigid (slot, [])
        when constructor && slot >= 0 && slot < g.outer.level ->
          Session.fail e g.token
            "a generalized constructor variable cannot be identified with a \
             parameter"
      | _ -> ())
    g.instances

let inherit_open_metas e (ctx : Session.ctx) (g : Session.generalization) =
  let created = g.created in
  (* Let a solved carrier introduce its parameters in creation order
     before collecting any remaining levels from their joins. *)
  let levels, others =
    List.partition
      (function _, _, Term.VDef (id, []) -> id = Term.level_type | _ -> false)
      (List.rev created)
  in
  List.iter
    (fun (meta, name, _) ->
      if Term.meta_solved e.Session.core meta then
        inherit_dependencies e ctx g name
          (open_metas e (zonk e ctx (Context.meta_term ctx meta))))
    (others @ levels);
  (* Knowing the inherited codomain's sort can now determine the level
     of the whole function type. Do this before freezing the variables. *)
  if g.created != created then Metas.settle e
