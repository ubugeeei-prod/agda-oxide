open Core
open Context
open Session
open Metas

(* Generalizable variables. A name declared in a [variable] block may be
   used in a signature without being bound there; it becomes a hidden
   argument of what the signature declares. *)

(* Extend the context with a declaration telescope. Untyped binders get a
   metavariable type that the rest of the declaration must determine. *)
(* Generalizable variables mentioned by a signature, with the spelling of
   their first use. *)
let generalized_name e ctx bound name found =
  if List.exists (String.equal name) bound || lookup ctx name >= 0 then found
  else
    match Scope.find e.scope name with
    | Some { entity = Generalizable index; _ }
      when not (List.exists (fun (other, _) -> Int.equal index other) found) ->
        (index, name) :: found
    | _ -> found

let rec generalized e ctx bound (expr : Parse.expr) found =
  match expr.form with
  | Parse.Ident when expr.first = expr.last ->
      generalized_name e ctx bound (text e expr.first) found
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
            (List.map (text e) binding.names @ bound, found))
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
                (text e name :: bound, found)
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
let in_source e (variable : generalizable) run =
  let origin =
    {
      e with
      tokens = variable.variable_tokens;
      path = variable.variable_path;
      scope = variable.variable_scope;
      constructor_obligations = [];
    }
  in
  let result = run origin in
  finish_constructor_scope origin;
  e.obligations <- origin.obligations;
  e.auxiliaries <- origin.auxiliaries;
  e.pending <- origin.pending;
  e.group <- origin.group;
  e.coinductive_faces <- origin.coinductive_faces;
  e.deferred <- origin.deferred;
  e.instance_obligations <- origin.instance_obligations;
  result

(* The shared tail identifies the declaration's actual slots. Reuse their
   current values, but look up names as they were at the declaration. *)
let captured_context ?(dependencies = []) e variable (ctx : ctx) =
  let added = ctx.level - variable.variable_level in
  if added < 0 || drop added ctx.telescope != variable.variable_telescope then
    unsupported e variable.variable_type.first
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
  with_names ctx (newer @ variable.variable_names)

(* A level that the type of a generalizable variable leaves open, made since
   [mark], as a metavariable over the variables of [outer] alone. One made
   under a binder of the type is first restricted to those. *)
let open_level e (outer : ctx) mark obligation =
  match
    ( Core.force e.core obligation.obligation_meta,
      Core.force e.core obligation.obligation_type )
  with
  | VFlex (meta, spine), VDef (id, []) when meta >= mark && id = Core.level_type
    -> (
      if List.length spine = outer.level then Some meta
      else
        let restricted = eval e outer (fresh_meta e outer) in
        let depth = Core.depth e.core in
        (try
           Core.equate e.core obligation.obligation_ctx.level
             obligation.obligation_meta restricted
         with Mismatch -> Core.restore_depth e.core depth);
        match
          ( Core.force e.core restricted,
            Core.force e.core obligation.obligation_meta )
        with
        | VFlex (fresh, _), VFlex (found, _) when Int.equal fresh found ->
            Some fresh
        | _ -> None)
  | _ -> None

let rec spine term arguments =
  match term with
  | App (fn, argument) -> spine fn (argument :: arguments)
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
    | Var index -> if index >= depth then Var (index + count) else term
    | Def _ | Con _ | Lit _ -> term
    | Meta _ | App _ -> (
        let head, arguments = spine term [] in
        let apply head arguments =
          List.fold_left
            (fun fn argument -> App (fn, go depth argument))
            head arguments
        in
        match head with
        | Meta meta -> (
            match position meta 0 metas with
            | Some index when List.length arguments >= arity ->
                apply (Var (depth + count - 1 - index)) (drop arity arguments)
            | _ -> apply head arguments)
        | _ -> apply (go depth head) arguments)
    | Lam (binder, body) -> Lam (binder, go (depth + 1) body)
    | Pi (binder, domain, body) ->
        Pi
          ( map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Proj (record, field, projection) ->
        Proj (go depth record, field, projection)
    | Sort (Universe level) -> Sort (Universe (go depth level))
    | Sort (Proposition level) -> Sort (Proposition (go depth level))
    | Sort (Strict level) -> Sort (Strict (go depth level))
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        term
  in
  go depth term

(* A term with the metavariables that are solved replaced by what they were
   solved to. Only what stands under such a metavariable is normalized. *)
let zonk ?(quote = Core.quote) e (ctx : ctx) term =
  let core = e.core in
  let rec go level env term =
    match term with
    | Var _ | Def _ | Con _ | Lit _ -> term
    | Meta _ | App _ -> (
        match (fst (spine term []), term) with
        | Meta meta, _ when Core.meta_solved core meta ->
            quote core level (Core.eval core env term)
        | _, App (fn, argument) -> App (go level env fn, go level env argument)
        | _ -> term)
    | Lam (binder, body) ->
        Lam (binder, go (level + 1) (VRigid (level, []) :: env) body)
    | Pi (binder, domain, body) ->
        Pi
          ( map_binder_terms (go level env) binder,
            go level env domain,
            go (level + 1) (VRigid (level, []) :: env) body )
    | Proj (record, field, projection) ->
        Proj (go level env record, field, projection)
    | Sort (Universe inner) -> Sort (Universe (go level env inner))
    | Sort (Proposition inner) -> Sort (Proposition (go level env inner))
    | Sort (Strict inner) -> Sort (Strict (go level env inner))
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        term
  in
  go ctx.level ctx.env term

(* The first application of an unsolved metavariable that [wanted] accepts,
   and how many binders it stands under. *)
let find_meta e wanted term =
  let rec go depth term =
    match term with
    | Var _ | Def _ | Con _ | Lit _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        None
    | Meta _ | App _ -> (
        let head, arguments = spine term [] in
        match head with
        | Meta meta when (not (Core.meta_solved e.core meta)) && wanted meta ->
            Some (meta, term, depth)
        | _ ->
            List.fold_left
              (fun found argument ->
                match found with None -> go depth argument | found -> found)
              (match head with Meta _ -> None | head -> go depth head)
              arguments)
    | Lam (_, body) -> go (depth + 1) body
    | Pi (_, domain, body) -> (
        match go depth domain with
        | None -> go (depth + 1) body
        | found -> found)
    | Proj (record, _, _) -> go depth record
    | Sort (Universe level | Proposition level | Strict level) -> go depth level
  in
  go 0 term

(* Other metavariables that a signature leaves open, such as the level in
   [… → Set _], are solved later by the clauses, and their solutions may
   need the generalized arguments. Each is replaced by a new metavariable
   that takes those as well. A hole inherited from a forward declaration
   must retain its own telescope, including when it has been pruned. *)
let rescope e (ctx : ctx) ~mark generalized term =
  let core = e.core in
  let outer meta = Core.eval core ctx.env (Context.meta_term ctx meta) in
  let arguments = List.rev_map (fun meta -> EApp (outer meta)) generalized in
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
          List.init depth (fun index -> VRigid (level - 1 - index, []))
          @ ctx.env
        in
        match Core.eval core env occurrence with
        | VFlex (found, spine) when Int.equal found meta -> (
            let origin = Core.origin core in
            Core.set_origin core (Core.meta_origin core meta);
            let wider = Core.fresh_meta core in
            Core.set_origin core origin;
            let saved = Core.depth core in
            try
              Core.equate core level
                (VFlex (meta, spine))
                (VFlex (wider, arguments @ spine));
              go (wider :: meta :: seen) term
            with Mismatch ->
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
        Core.tick e.core;
        match term with
        | Meta meta -> (
            match Hashtbl.find_opt positions meta with
            | Some dependency when seen.(dependency) <> owner ->
                seen.(dependency) <- owner;
                dependencies.(owner) <- dependency :: dependencies.(owner);
                users.(dependency) <- users.(dependency) + 1;
                if dependency >= owner then already_ordered := false
            | _ -> ())
        | App (left, right) | Pi (_, left, right) ->
            visit owner left;
            visit owner right
        | Lam (_, body)
        | Proj (body, _, _)
        | Sort (Universe body | Proposition body | Strict body) ->
            visit owner body
        | Var _ | Def _ | Con _ | Lit _
        | Sort
            ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
            | Level_universe | Size_universe ) ->
            ()
      in
      Array.iteri
        (fun index (_, _, type_) -> visit index (quote e ctx type_))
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
        if !remaining <> 0 then fail e token "cyclic generalization dependency";
        !ordered

(* The unsolved metavariables of [term], each once, in order. *)
let open_metas e term =
  let rec go found term =
    match term with
    | Var _ | Def _ | Con _ | Lit _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        found
    | Meta meta ->
        if Core.meta_solved e.core meta || List.mem meta found then found
        else meta :: found
    | App (left, right) | Pi (_, left, right) -> go (go found left) right
    | Lam (_, body)
    | Proj (body, _, _)
    | Sort (Universe body | Proposition body | Strict body) ->
        go found body
  in
  List.rev (go [] term)

(* A variable solved to a term with open metavariables passes them on, as
   in Agda: in [Any P ⊆ Any Q] with [Q : Pred V q], [V] becomes [Key × V′]
   for the implicit [V′] of [Any], which is generalized as well. Only a
   metavariable made for this signature over its context alone and of a
   known type is taken, with the metavariables its type leaves open. *)
let inherit_dependencies e (ctx : ctx) (g : generalization) parent metas =
  let known meta =
    List.exists (fun (other, _, _) -> Int.equal other meta) g.created
  in
  (* A metavariable made under binders of the signature is pruned to one
     over the context when a variable is solved; its type then must not
     mention those binders either. *)
  let rec mentions_inner inner depth = function
    | Var index -> index >= depth && index - depth < inner
    | Def _ | Con _ | Lit _ | Meta _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        false
    | App (left, right) ->
        mentions_inner inner depth left || mentions_inner inner depth right
    | Pi (_, domain, body) ->
        mentions_inner inner depth domain
        || mentions_inner inner (depth + 1) body
    | Lam (_, body) -> mentions_inner inner (depth + 1) body
    | Proj (body, _, _) | Sort (Universe body | Proposition body | Strict body)
      ->
        mentions_inner inner depth body
  in
  (* In [cong f eq], solving the type of [f] prunes the implicit
     codomain to the outer scope. Its universe level was also inserted
     under [eq] and must follow the codomain out. Only restrict an
     actual level argument, never an arbitrary level expression. *)
  let restrict_sort type_ =
    match Core.force e.core type_ with
    | VSort (VUniverse value) -> (
        match Core.force e.core value with
        | VFlex (level, _) when level >= g.mark ->
            ignore
              (List.find_map
                 (fun obligation ->
                   Core.tick e.core;
                   match Core.force e.core obligation.obligation_meta with
                   | VFlex (found, _) when found = level ->
                       open_level e ctx g.mark obligation
                   | _ -> None)
                 e.obligations)
        | _ -> ())
    | _ -> ()
  in
  let type_of meta =
    List.find_map
      (fun obligation ->
        let level = obligation.obligation_ctx.level in
        match Core.force e.core obligation.obligation_meta with
        | VFlex (found, spine)
          when Int.equal found meta && level >= ctx.level
               && List.length spine = ctx.level ->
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
            Ids.replace e.session.kept_types meta (ctx.level, type_);
            Ids.replace e.session.meta_names meta name;
            g.created <- (meta, name, type_) :: g.created;
            take name 0 (open_metas e (quote e ctx type_));
            take parent (count + 1) rest)
  in
  (* A solved variable can reveal several indices in a different order
     from the applications that introduced them. Generalize the inherited
     indices by creation order before sorting their type dependencies. *)
  match metas with
  | [] | [ _ ] -> take parent 0 metas
  | _ -> take parent 0 (List.sort Int.compare metas)

let inherit_open_metas e (ctx : ctx) (g : generalization) =
  let created = g.created in
  let applied meta =
    List.fold_left
      (fun fn slot -> App (fn, Var (ctx.level - 1 - slot)))
      (Meta meta)
      (List.init ctx.level Fun.id)
  in
  List.iter
    (fun (meta, name, _) ->
      if Core.meta_solved e.core meta then
        inherit_dependencies e ctx g name
          (open_metas e (zonk e ctx (applied meta))))
    (List.rev g.created);
  (* Knowing the inherited codomain's sort can now determine the level
     of the whole function type. Do this before freezing the variables. *)
  if g.created != created then settle e

let applied_meta (ctx : ctx) meta = Context.meta_term ctx meta

let bound_arity (ctx : ctx) =
  List.fold_left
    (fun count bound -> if bound then count + 1 else count)
    0 ctx.bound

let binder_for g meta name =
  match List.assoc_opt meta g.annotated_variables with
  | Some binder -> { binder with name }
  | None -> { (Core.explicit name) with visibility = Implicit }

let open_variables e g =
  List.filter
    (fun (meta, _, _) -> not (Core.meta_solved e.core meta))
    (List.rev g.created)

let telescope e ctx g variables metas term =
  let arity = bound_arity ctx in
  let rec binders earlier = function
    | [] -> []
    | (meta, name, type_) :: rest ->
        ( binder_for g meta name,
          abstract_metas ~arity (List.rev earlier) (quote e ctx type_) )
        :: binders (meta :: earlier) rest
  in
  List.fold_right
    (fun (binder, type_) body -> Pi (binder, type_, body))
    (binders [] variables)
    (abstract_metas ~arity metas term)

(* The signature cannot abstract occurrences hidden behind a fresh
   helper definition. Give that definition its own parameters between
   the section and the local binders, leaving the actual metas visible at
   its call site. Do not freeze them until the whole signature is checked. *)
let signature_scope e (ctx : ctx) (g : generalization) =
  (* Implicit levels in the checked argument may still be aliases of a
     variable's level. Resolve those before replacing metas by binders. *)
  settle e;
  inherit_open_metas e g.outer g;
  let variables = order_variables e g.outer g.token (open_variables e g) in
  let metas = List.map (fun (meta, _, _) -> meta) variables in
  let close_type type_ =
    close_above g.outer.level ctx type_
    |> zonk e g.outer
    |> telescope e g.outer g variables metas
    |> close g.outer
  in
  let arity = bound_arity g.outer in
  let abstract inner term =
    let level = ctx.level + inner in
    let env =
      if inner = 0 then ctx.env
      else (
        Core.charge e.core inner;
        let rec extend env i =
          if i = level then env else extend (VRigid (i, []) :: env) (i + 1)
        in
        extend ctx.env ctx.level)
    in
    abstract_metas ~depth:(level - g.outer.level) ~arity metas
      (zonk e { ctx with level; env } term)
  in
  let arguments =
    List.map
      (fun meta -> quote e ctx (eval e g.outer (applied_meta g.outer meta)))
      metas
  in
  (abstract, close_type, arguments)

let capture_signature e ctx g body =
  let abstract, close_type, arguments = signature_scope e ctx g in
  (abstract 0 body, close_type, arguments)

(* Make hidden arguments of the metavariables for generalizable variables
   that the signature left unsolved, in the order they were made: a variable
   after the variables its type mentions. *)
let generalize_variables e (ctx : ctx) (g : generalization) term =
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
                && Core.meta_solved e.core other
                &&
                match
                  Core.force e.core (eval e ctx (applied_meta ctx other))
                with
                | VFlex (found, _) -> Int.equal found meta
                | _ -> false)
              g.created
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
              open_metas e (Core.quote e.core equation.level value)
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
        finish_declaration ~defer:true e (Core.meta_count e.core);
      let held =
        List.filter
          (fun (meta, _, _) -> not (Core.meta_solved e.core meta))
          held
      in
      List.iter (fun (meta, _, _) -> Core.freeze_meta e.core meta) held;
      let variables = order_variables e ctx g.token (variables @ held) in
      let metas = List.map (fun (meta, _, _) -> meta) variables in
      (* A relevant instance argument that waited for the variables is
         searched for now that they stand for bound ones, before the other
         open metavariables take them as arguments. *)
      let waiting =
        List.filter
          (fun obligation ->
            obligation.instance_deferred && obligation.instance_relevant
            && instance_meta obligation >= g.mark)
          e.instance_obligations
      in
      if waiting <> [] then (
        e.session.bound_generalized <-
          List.map
            (fun (meta, name, _) ->
              let level, type_ = Ids.find e.session.kept_types meta in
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

let variable_parameters e (g : generalization) mark name term =
  (* A level that the type leaves open, as in [Whatever : Set _], is
     generalized with the variable. *)
  List.iter
    (fun obligation ->
      match open_level e g.outer mark obligation with
      | Some meta
        when not
               (List.exists
                  (fun (other, _, _) -> Int.equal other meta)
                  g.created) ->
          let type_ = VDef (Core.level_type, []) in
          Core.keep_meta e.core meta;
          Ids.replace e.session.kept_types meta (g.outer.level, type_);
          Ids.replace e.session.meta_names meta (name ^ ".ℓ");
          g.created <- (meta, name ^ ".ℓ", type_) :: g.created
      | _ -> ())
    (List.rev e.obligations);
  (* In [variable v : V _ _], insert the open parameters before
     [v] and before any independent variable encountered later. *)
  if Core.meta_count e.core > mark then
    inherit_dependencies e g.outer g name (open_metas e (zonk e g.outer term))

let variable_spelling aliases index variable =
  Option.value (List.assoc_opt index aliases) ~default:variable.variable

(* The metavariable that stands for a generalizable variable in the
   signature being elaborated. The variables its type mentions are made for
   it alone, and named after it. *)
let instance e index =
  match e.generalizing with
  | None -> raise (Internal "no signature is being generalized")
  | Some g -> (
      match
        List.find_opt (fun (other, _, _) -> Int.equal other index) g.instances
      with
      | Some (_, meta, type_) -> (meta, type_)
      | None ->
          let variable = e.session.generalizables.(index) in
          let name =
            if g.owner = "" then
              variable_spelling g.telescope_aliases index variable
            else g.owner ^ "." ^ variable.variable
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
          settle e;
          variable_parameters e g mark name term;
          e.obligations <- e.obligations @ outer_obligations;
          let type_ = eval e g.outer term in
          Core.set_origin e.core g.token;
          let meta = eval e g.outer (typed_meta e g.outer g.token type_) in
          (match meta with
          | VFlex (id, _) ->
              Core.keep_meta e.core id;
              Ids.replace e.session.kept_types id (g.outer.level, type_);
              Ids.replace e.session.meta_names id name;
              g.created <- (id, name, type_) :: g.created;
              let binder = variable.variable_binder in
              if
                binder.erased || binder.irrelevant
                || binder.visibility = Instance
              then
                g.annotated_variables <- (id, binder) :: g.annotated_variables
          | _ -> raise (Internal "a generalizable variable's metavariable"));
          g.instances <- (index, meta, type_) :: g.instances;
          (meta, type_))

let new_scope ?(telescope_aliases = []) ~mark outer token =
  {
    outer;
    token;
    mark;
    instances = [];
    telescope_aliases;
    created = [];
    annotated_variables = [];
    owner = "";
    captured_references = None;
  }

let written_variable e (g : generalization) meta =
  List.exists
    (fun (_, value, _) ->
      Core.tick e.core;
      match Core.force e.core value with
      | VFlex (written, _) -> meta = written
      | _ -> false)
    g.instances

(* A constructor result can determine a dependency of a variable's type.
   In [c : D A] with [A : Set ℓ], the omitted parameter of [D] fixes
   [A.ℓ] before it becomes a separate field. A variable written in the
   signature stays rigid here, including when solved to a dependency.
   The complete result check still runs after generalization. *)
let constrain_constructor e (ctx : ctx) (g : generalization) id term =
  let dependency meta =
    List.exists
      (fun (other, _, _) ->
        Core.tick e.core;
        other = meta)
      g.created
    && not (written_variable e g meta)
  in
  let rec result level value =
    Core.tick e.core;
    match Core.force e.core value with
    | VPi (_, _, body) ->
        result (level + 1) (Core.instantiate e.core body (VRigid (level, [])))
    | VDef (target, spine) when target = id ->
        List.iteri
          (fun slot argument ->
            if slot < ctx.level then
              match Core.force e.core argument with
              | VFlex (meta, _) when dependency meta ->
                  ignore
                    (Core.try_equate e.core level argument (slot_value ctx slot))
              | _ -> ())
          (arguments_of_spine spine)
    | _ -> ()
  in
  (* Each named instance contributed one entry. Only dependencies can
     have contributed any more. *)
  if ctx.level > 0 && List.compare_lengths g.created g.instances > 0 then
    result ctx.level (eval e ctx term)

(* Overloaded points and untyped endpoint fields can both leave the
   carrier of a path constructor open. Use the declared parameters to
   constrain a fresh carrier. Datatypes still checks the full
   result, endpoints and positivity after generalization. *)
let constrain_path_carrier e (ctx : ctx) g first id term =
  let rec result level value =
    Core.tick e.core;
    match Core.force e.core value with
    | VPi (_, _, closure) ->
        result (level + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | other -> (
        match path_type e other with
        | None -> ()
        | Some (_, family, _, _) -> (
            match
              Core.force e.core (Core.apply e.core family (VRigid (level, [])))
            with
            | VFlex (meta, _) as carrier
              when meta >= first && not (written_variable e g meta) ->
                let target =
                  VDef (id, List.map (fun value -> EApp value) ctx.env)
                in
                ignore (Core.try_equate e.core (level + 1) carrier target)
            | _ -> ()))
  in
  match datatype_of e id with
  | Some info when info.indices = 0 && info.parameters = ctx.level ->
      result ctx.level (eval e ctx term)
  | _ -> ()

(* Elaborate a signature in the section context and return its type over that
   context. The generalizable variables it mentions are metavariables while
   it is elaborated; those that are left become hidden arguments. *)
(* A type signature is checked in compile-time mode, except, without K, the
   type of a constructor or a field ([compile_time] false). *)
let signature ?(sorts = false) ?(compile_time = true) ?variable ?constructor e
    (ctx : ctx) (type_ : Parse.expr) =
  let enclosing = e.generalizing in
  let g = new_scope ~mark:(Core.meta_count e.core) ctx type_.first in
  e.generalizing <- Some g;
  (* [sorts]: the sort of the type is wanted, as for a record's field. *)
  let unused = e.sorts_unused in
  e.sorts_unused <- not sorts;
  let constructors = e.constructor_obligations in
  let instances = e.instance_obligations in
  let first = Core.meta_count e.core in
  let term, sort =
    erased_position e compile_time (fun () -> Expression.check_type e ctx type_)
  in
  e.sorts_unused <- unused;
  if e.constructor_obligations == constructors then settle e;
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
  then finish_declaration ~defer:true e (Core.meta_count e.core);
  (* Agda searches for an instance argument that still waits once the
     generalizable variables are bound, as [computeGeneralization] runs
     under [postponeInstanceConstraints]. *)
  e.instance_obligations <-
    List.map
      (fun obligation ->
        if instance_meta obligation >= first && not obligation.instance_deferred
        then { obligation with instance_deferred = true }
        else obligation)
      e.instance_obligations;
  e.generalizing <- enclosing;
  Option.iter (fun name -> variable_parameters e g first name term) variable;
  (* A solved dependency can expose a fresh index. In [W (lam t)] the
     type of [t] fixes its length to [suc ?n]. Inherit [?n] before the
     constructor target fixes it to the parameter of [W]. *)
  inherit_open_metas e ctx g;
  Option.iter (fun id -> constrain_constructor e ctx g id term) constructor;
  let term, count = generalize_variables e ctx g term in
  (term, sort, count)
