let function_of e name =
  if String.equal name "_" then
    Option.map fst
      (List.find_opt
         (fun (_, token) ->
           (Lex.token e.Session.tokens token).#kind = Lex.Underscore)
         e.pending)
  else
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ } when Session.is_pending e id
      ->
        Some id
    | _ -> None

(* Termination sees through abstract and opaque blocks. Definitions
   from a NON_TERMINATING signature stay sealed. Reject mixed groups
   before disclosing any tree, including generated local helpers. *)
let end_group e =
  if e.Session.pending = [] && e.nesting = 0 && e.group <> [] then (
    (* All pending splits are now available. Discharge the saved body ranges
       before termination analysis inspects the instantiated clauses. *)
    (match e.deferred with
    | [] -> ()
    | ranges ->
        let due, others =
          List.partition
            (fun (id, _, _) ->
              id >= 0
              && List.exists
                   (fun (other, _) ->
                     Core.tick e.core;
                     id = other)
                   e.group)
            ranges
        in
        if due <> [] then (
          e.deferred <- others;
          Metas.finish_declaration e (Core.meta_count e.core)
            ~also:(List.map (fun (_, first, limit) -> (first, limit)) due)));
    (match e.cumulative_mutual with
    | None -> ()
    | Some mark as mutual ->
        e.cumulative_mutual <- None;
        Fun.protect
          ~finally:(fun () -> e.cumulative_mutual <- mutual)
          (fun () -> Metas.finish_declaration e mark));
    let group = e.group in
    e.group <- [];
    let captures = e.termination_captures in
    e.termination_captures <- [];
    (match group with
    | (first, _) :: (_ :: _ as rest) ->
        let marked id =
          match Session.Ids.find_opt e.session.seals id with
          | Some { Session.owner = Session.Non_terminating; _ } -> true
          | _ -> false
        in
        let sealed = marked first in
        List.iter
          (fun (id, token) ->
            if marked id <> sealed then
              Session.unsupported e token "NON_TERMINATING in a mutual group")
          rest
    | _ -> ());
    let disclosed =
      List.filter_map
        (fun (id, _) ->
          match Session.Ids.find_opt e.session.seals id with
          | Some { Session.owner = Session.Non_terminating; _ } -> None
          | Some seal when (Core.global e.core id).Core.sealed ->
              Session.disclose e id seal;
              Some id
          | _ -> None)
        group
    in
    e.session.shown <- disclosed @ e.session.shown;
    Fun.protect
      ~finally:(fun () -> Session.conceal e)
      (fun () -> Termination.check ~captures e group);
    (* Agda's [checkProjectionLikeness_] examines only a completed
       singleton group. The kernel can then inspect its checked clauses. *)
    match group with
    | [ (id, _) ]
      when Options.projection_like e.options
           && not
                (Session.Ids.mem e.session.seals id
                || Session.Ids.mem e.session.irrelevant id
                || Session.Ids.mem e.session.not_projection_like id) ->
        (Core.global e.core id).Core.projection_status <-
          Core.Projection_candidate
    | _ -> ());
  Positivity.close e;
  (* Observe coinductive clauses only after checking all recursive
     calls, including calls through an enclosing where block. *)
  if
    e.group = [] && e.pending = [] && e.nesting = 0 && e.coinductive_faces <> []
  then (
    let faces = List.rev e.coinductive_faces in
    e.coinductive_faces <- [];
    let mark = Core.meta_count e.core in
    List.iter (fun (head, face) -> Copatterns.check_boundary e head face) faces;
    Metas.finish_declaration e mark)

(* The clauses of a sealed definition are checked where its own kind of
   sealed definitions unfold, and what they declare is sealed alike. *)
let checking_body e id check =
  (* A definition in a sealed block is sealed even when its signature is
     declared outside the block. *)
  if
    e.Session.sealing <> Session.Transparent
    && not (Session.Ids.mem e.session.seals id)
  then Session.seal e id;
  match Session.Ids.find_opt e.session.seals id with
  | None -> check ()
  | Some seal ->
      let unfolding, sealing =
        match seal.Session.owner with
        | Session.Non_terminating -> (Session.concrete, Session.Transparent)
        | Session.Abstract_in _ ->
            ( { Session.concrete with Session.abstract = true },
              Session.Sealing_abstract )
        | Session.Opaque_in block ->
            ( { Session.concrete with Session.block },
              Session.Sealing_opaque block )
      in
      let outer = e.sealing in
      e.sealing <- sealing;
      Fun.protect
        ~finally:(fun () -> e.sealing <- outer)
        (fun () -> Session.with_unfolding e unfolding check)

(* Abstract and opaque definitions never learn their types from their
   clauses. *)
let missing_sealed_signature e token name =
  Session.fail e token
    (Printf.sprintf "Missing type signature for %s definition %s."
       (match e.Session.sealing with
       | Session.Sealing_opaque _ -> "opaque"
       | Session.Transparent | Session.Sealing_abstract -> "abstract")
       name)

let[@zero_alloc strict] declaration_deferral e ~defer_metas =
  if defer_metas || e.Session.defer_local_types then Some true else None

type overlap = More_patterns | Specialized | Disjoint

let rec compare_patterns core earlier later =
  match (earlier, later) with
  | Session.P_as (_, _, earlier), _ -> compare_patterns core earlier later
  | _, Session.P_as (_, _, later) -> compare_patterns core earlier later
  | Session.P_con (left, left_fields, _), Session.P_con (right, right_fields, _)
    ->
      if List.exists (fun id -> List.mem id right) left then
        compare_arguments core left_fields right_fields
      else Disjoint
  | Session.P_literal (left, _), Session.P_literal (right, _) ->
      if Core.equal_literals left right then More_patterns else Disjoint
  | ( (Session.P_con _ | Session.P_literal _),
      (Session.P_var _ | Session.P_wild | Session.P_dot _) ) ->
      Specialized
  | Session.P_absurd _, _ | _, Session.P_absurd _ -> Disjoint
  | _ -> More_patterns

and compare_arguments core (earlier : Session.arg_pattern list)
    (later : Session.arg_pattern list) =
  Core.tick core;
  match (earlier, later) with
  | first :: earlier, second :: later
    when first.Session.visibility = second.Session.visibility
         && first.argument = second.argument -> (
      match compare_patterns core first.pattern second.pattern with
      | More_patterns -> compare_arguments core earlier later
      | (Specialized | Disjoint) as result -> result)
  | _ -> More_patterns

(* Abstraction has already assigned these patterns to telescope slots and
   absorbed variables and wildcards. Compare the remaining patterns in slot
   order, including a constructor in a position the later clause leaves free. *)
let rec compare_active core earlier later =
  Core.tick core;
  match (earlier, later) with
  | [], _ -> More_patterns
  | (_, first) :: _, (_, second) :: rest when second < first ->
      compare_active core earlier rest
  | (left, first) :: earlier, (right, second) :: later when first = second -> (
      match compare_patterns core left right with
      | More_patterns -> compare_active core earlier later
      | (Specialized | Disjoint) as result -> result)
  | (left, _) :: earlier, _ -> (
      match compare_patterns core left Session.P_wild with
      | More_patterns -> compare_active core earlier later
      | (Specialized | Disjoint) as result -> result)

let rec copy_clause (node : Session.node) =
  let catchall =
    match node.Session.catchall with
    | Session.Needed token -> Session.Marked token
    | other -> other
  in
  {
    node with
    Session.catchall;
    Session.used = false;
    Session.children = List.map copy_clause node.children;
  }

(* A single inexact leaf justifies the pragma on the whole source clause. *)
let rec check_catchalls e id nodes =
  List.iter
    (fun node ->
      (match node.Session.catchall with
      | Session.Marked token ->
          Session.warn e token UselessPragma
            ("Superfluous CATCHALL pragma\nwhen checking the definition of "
            ^ Core.short_name (Core.global e.Session.core id).Core.name)
      | Session.Unmarked | Session.Needed _ -> ());
      if node.children <> [] then check_catchalls e id node.children)
    nodes

let rec wrap count tree =
  if count = 0 then tree else wrap (count - 1) (Core.Bind tree)

let close_clause_tree ~parameters ~definitions tree =
  wrap parameters
    (List.fold_left (fun tree term -> Core.Bound (term, tree)) tree definitions)

(* Agda.TypeChecking.Inlining checks the free variables of a single
   compiled Done body. Count the module parameters too, but not variables
   bound inside the body. A meta may acquire different uses later. *)
let auto_inline core owner tree =
  match Termination.inline_body 0 tree with
  | None | Some (0, _) -> false
  | Some (arity, body) ->
      Core.charge core arity;
      let seen = Bytes.make arity '\000' in
      let rec linear depth term =
        Core.tick core;
        let saved = Core.depth core in
        Core.enter core;
        let accepted =
          match term with
          | Core.Var index when index >= depth ->
              let slot = index - depth in
              if slot >= arity || Bytes.get seen slot <> '\000' then false
              else (
                Bytes.set seen slot '\001';
                true)
          | Core.Lam (_, body) -> linear (depth + 1) body
          | Core.Pi (binder, domain, body) ->
              binder.Core.tactic = None && linear depth domain
              && linear (depth + 1) body
          | Core.App (fn, argument) -> linear depth fn && linear depth argument
          | Core.Proj (record, _, _) -> linear depth record
          | Core.Sort
              (Core.Universe level | Core.Proposition level | Core.Strict level)
            ->
              linear depth level
          (* A recursive cycle must not unfold while its termination
             check is still pending. Only follow older definitions. *)
          | Core.Def id -> id < owner
          | Core.Meta _ -> false
          | Core.Var _ | Core.Con _ | Core.Lit _ | Core.Sort _ -> true
        in
        Core.restore_depth core saved;
        accepted
      in
      linear 0 body && Bytes.contains seen '\000'

let remember_captures e id (ctx : Session.ctx) =
  if e.Session.where_prefix > 0 && e.where_prefix <= ctx.level then
    let ctx = Context.truncate ctx e.where_prefix in
    if List.exists not ctx.bound then (
      Core.charge e.Session.core ctx.level;
      let level = ref ctx.level in
      let values =
        List.rev_map2
          (fun bound value ->
            let value = Core.force_operand e.Session.core value in
            decr level;
            match value with
            | Core.VRigid (slot, []) when slot = !level -> None
            | _ when bound -> None
            | _ -> Some value)
          ctx.bound ctx.env
      in
      if List.exists Option.is_some values then
        e.termination_captures <-
          (id, Iarray.of_list values) :: e.termination_captures)

(* Agda counts variables after reducing projections and unfolding earlier
   inline definitions. Our clauses still apply fields to inferred record
   parameters, which can mention the whole telescope. Recognize only a
   chain of projections selecting the final binder or waiting for that one
   argument. All other binders are then unused. Keep the original clause
   for checking any calls in discarded arguments during inlining. *)
let forwards_projection e owner tree =
  let core = e.Session.core in
  let remaining = ref 64 in
  let step () =
    if !remaining = 0 then false
    else (
      decr remaining;
      Core.tick core;
      true)
  in
  let rec selector owner count tree =
    if not (step ()) then None
    else
      match tree with
      | Core.Bind rest -> selector owner (count + 1) rest
      | Core.Body body when count > 0 -> (
          match receiver owner body with
          | Some `Applied when count > 1 -> Some count
          | Some `Missing -> Some (count + 1)
          | _ -> None)
      | _ -> None
  and receiver owner term =
    let rec call given fn =
      if not (step ()) then None
      else
        match fn with
        | Core.App (fn, _) -> call (given + 1) fn
        | Core.Def id when id >= 0 && id < owner -> (
            let arity =
              match Session.projection_site e id with
              | Some (origin, position) when origin = id -> Some (position + 1)
              | _ when Session.Ids.mem e.session.inline id -> (
                  match (Core.global core id).definition with
                  | Core.Function { tree = Some tree; _ } -> selector id 0 tree
                  | _ -> None)
              | _ -> None
            in
            match (arity, term) with
            | Some needed, _ when needed = given + 1 -> Some `Missing
            | Some needed, Core.App (_, arg) when needed = given -> (
                match arg with
                | Core.Var 0 -> Some `Applied
                | _ when receiver owner arg = Some `Applied -> Some `Applied
                | _ -> None)
            | _ -> None)
        | _ -> None
    in
    call 0 term
  in
  Option.is_some (selector owner 0 tree)

let install_function e id parameters tree =
  let tree = wrap parameters tree in
  Session.install e id tree;
  if
    Options.auto_inline e.Session.options
    && (not e.shadowing)
    && (auto_inline e.core id tree || forwards_projection e id tree)
  then Session.Ids.replace e.session.inline id ()

let compile_with_mode ?postpone e mode problem =
  let outer = e.Session.clause_mode in
  e.clause_mode <- mode;
  Fun.protect
    (fun () -> Clauses.compile ?postpone e problem)
    ~finally:(fun () -> e.clause_mode <- outer)

(* A clause excluded by coverage still has to type check under its own
   patterns. Check it independently and keep the original decision tree. *)
let check_unreachable_clauses ~postpone e (p : Session.problem) =
  let checked =
    List.filter_map
      (fun (row : Session.row) ->
        let node = row.Session.rhs.node in
        if
          node.Session.used || node.body = None || node.children <> []
          || node.where_ <> None || node.withs <> [] || node.rewrites <> []
          || node.using_ <> []
        then None
        else
          let isolated = copy_clause node in
          let isolated_row =
            { row with Session.rhs = { row.rhs with Session.node = isolated } }
          in
          ignore
            (compile_with_mode ~postpone e (Session.Partial p.Session.owner)
               { p with Session.rows = [ isolated_row ] });
          if isolated.Session.used then
            let token =
              match row.rest with
              | pattern :: _ when node.token = p.owner_token ->
                  pattern.Session.origin
              | _ -> node.token
            in
            Some (node, token)
          else None)
      p.rows
  in
  List.iter
    (fun (node, token) ->
      Session.warn e token UnreachableClauses "Unreachable clause";
      node.Session.used <- true)
    checked

(* An earlier decision-tree split can specialize variables captured by a
   rewrite, a local where block, or an inferred pattern lambda. Check the
   source clause under its own patterns and call it from selected branches. *)
let compile_clause_bodies ?(postpone = false) ~parameters ?(definitions = []) e
    (p : Session.problem) =
  let global = Core.global e.Session.core p.owner in
  let rec rewrites (node : Session.node) =
    node.Session.rewrites <> [] || List.exists rewrites node.children
  in
  let rec has_pattern_lambda (expr : Parse.expr) =
    Core.tick e.Session.core;
    match expr.form with
    | Parse.Ext_lambda _ -> true
    | Parse.Raw_app atoms -> List.exists has_pattern_lambda atoms
    | Parse.Paren expr
    | Parse.Braces expr
    | Parse.Double_braces expr
    | Parse.Named (_, expr) ->
        has_pattern_lambda expr
    | _ -> false
  in
  let needs_helper (node : Session.node) =
    rewrites node
    ||
    match node.body with
    | Some body when p.boundaries = [] && node.withs = [] && node.using_ = []
      -> (
        match node.where_ with
        | Some (Parse.Local_where _) -> true
        | None -> has_pattern_lambda body
        | Some (Parse.Named_where _) -> false)
    | _ -> false
  in
  let specialized (earlier : Session.row) (later : Session.row) =
    match compare_active e.core earlier.active later.active with
    | Specialized -> true
    | Disjoint -> false
    | More_patterns ->
        compare_arguments e.core earlier.rest later.rest = Specialized
  in
  let rec scan prior helpers = function
    | [] -> helpers
    | row :: rest -> (
        let node = row.Session.rhs.node in
        match node.Session.where_ with
        | Some (Parse.Named_where _) -> helpers
        | _ ->
            let helpers =
              if
                needs_helper node
                && List.exists (fun earlier -> specialized earlier row) prior
              then (
                let cloned = copy_clause node in
                let row =
                  {
                    row with
                    Session.rhs = { row.rhs with Session.node = cloned };
                  }
                in
                e.auxiliaries <- e.auxiliaries + 1;
                let name =
                  Printf.sprintf "%s-clause-%d"
                    (Core.short_name global.Core.name)
                    e.auxiliaries
                in
                let helper =
                  Core.add_global e.core ~name:(Session.qualified e name)
                    ~type_:global.type_ ~type_value:global.type_value
                    (Core.Function
                       {
                         Core.tree = None;
                         Core.constant = None;
                         Core.builtin = None;
                       })
                in
                let tree =
                  compile_with_mode e (Session.Partial helper)
                    {
                      p with
                      Session.rows = [ row ];
                      Session.owner = helper;
                      Session.owner_token = node.token;
                    }
                in
                (match Patterns.unused_node [ cloned ] with
                | Some node ->
                    Session.fail e node.Session.token
                      "this clause is unreachable and was not checked"
                | None -> ());
                Session.install e helper
                  (close_clause_tree ~parameters ~definitions tree);
                if parameters = p.ctx.level then
                  remember_captures e helper p.ctx;
                e.group <- (helper, node.token) :: e.group;
                (node, helper) :: helpers)
              else helpers
            in
            scan (row :: prior) helpers rest)
  in
  let helpers =
    match p.rows with
    | [] | [ _ ] -> []
    | _ :: later as rows ->
        if List.exists (fun row -> needs_helper row.Session.rhs.node) later then
          scan [] [] rows
        else []
  in
  match helpers with
  | [] -> Clauses.compile ~postpone e p
  | _ ->
      compile_with_mode ~postpone e
        (Session.Uses_clause_functions
           { owner = p.owner; parameters; initial_level = p.ctx.level; helpers })
        p

(* The open metavariables of the signature of [id]. *)
let signature_open_count e id =
  List.fold_left
    (fun count (other, first, limit) ->
      if other <> id then count
      else
        let count = ref count in
        for meta = first to limit - 1 do
          if
            not
              (Core.meta_solved e.Session.core meta
              || Core.meta_frozen e.core meta)
          then incr count
        done;
        !count)
    0 e.deferred

(* As upstream's mutual block, whose metavariables are frozen when it ends:
   a function other than [waiting] is declared without its clauses yet. *)
let mutual_block_open e waiting =
  List.exists (fun (other, _) -> not (List.mem other waiting)) e.Session.pending

(* The remaining clauses of a mutual block can still determine an earlier
   function's signature. Hand its open ranges to the next pending function
   so the last definition checks them before the group is closed. The
   current clause bodies are still due at their ordinary boundary. *)
let signature_ranges e id =
  let own, others =
    List.partition (fun (other, _, _) -> other = id) e.Session.deferred
  in
  let next =
    match e.pending with
    | [] | [ _ ] -> None
    | _
      when own = [] || e.nesting <> 0 || e.defer_local_types
           || signature_open_count e id = 0 ->
        None
    | pending ->
        List.find_map
          (fun (other, _) ->
            if other = id then None
            else
              match (Core.global e.core other).Core.definition with
              | Core.Function _ -> Some other
              | _ -> None)
          pending
  in
  match next with
  | None ->
      e.deferred <- others;
      List.map (fun (_, first, limit) -> (first, limit)) own
  | Some next ->
      e.deferred <-
        List.fold_left
          (fun rest (_, first, limit) -> (next, first, limit) :: rest)
          others own;
      []

(* The scope that the clauses of a definition are checked in. *)
let current_scope e =
  {
    Session.scope_names = e.Session.scope;
    Session.scope_fixities = e.fixities;
    Session.scope_instances = e.scoped_instances;
  }

(* Run [run] in the scope [written], where the clauses of a postponed
   definition were written, and return to the current scope afterwards. *)
let in_scope e (written : Session.written_scope) run =
  let current = current_scope e in
  e.Session.scope <- written.Session.scope_names;
  e.fixities <- written.scope_fixities;
  e.scoped_instances <- written.scope_instances;
  Fun.protect run ~finally:(fun () ->
      e.scope <- current.Session.scope_names;
      e.fixities <- current.scope_fixities;
      e.scoped_instances <- current.scope_instances)

let pending_path_domain e ctx domain body =
  Options.cubical e.Session.options = `Full
  && Option.is_some
       (Session.path_type e
          (Core.instantiate e.core body (Core.VRigid (ctx.Context.level, []))))
  && Session.term_has_meta e (Session.quote e ctx domain)

(* A local [(x , (y , z))] can expose the outer record before its
   field family is known. As for a pattern lambda, let the enclosing
   use determine that family before attempting the nested split. *)
let pending_record_split e ctx domain (nodes : Session.node list) =
  match nodes with
  | {
      Session.patterns =
        {
          Session.visibility = Core.Explicit;
          Session.pattern = Session.P_con (_, fields, _);
          _;
        }
        :: _;
      _;
    }
    :: _
    when List.exists
           (fun (field : Session.arg_pattern) ->
             Core.tick e.Session.core;
             match field.Session.pattern with
             | Session.P_con _ -> true
             | _ -> false)
           fields -> (
      match Core.force e.core domain with
      | Core.VDef (data, _ :: _) as record -> (
          match Session.datatype_of e data with
          | Some { Core.record = true; Core.defined = true; _ } ->
              Session.term_has_meta e (Session.quote e ctx record)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* [written_in]: a postponed definition is checked again in the scope its
   clauses are written in. *)
let rec define_function ?(trailing = Session.As_written) ?written_in
    ?field_modules ?(defer_metas = false) ?(boundaries = []) e ctx id token
    nodes =
  let written = Option.value written_in ~default:(current_scope e) in
  let postpone =
    signature_open_count e id > 0
    &&
    match e.Session.postponed_definitions with
    | None -> false
    | Some waiting ->
        e.nesting = 0
        && mutual_block_open e
             (id :: List.map (fun waiting -> waiting.Session.definition) waiting)
        (* As upstream's [CheckFunDef] constraint, a where helper whose
           split is stuck on a metavariable of its signature waits for
           the enclosing clause's use, as [go m] fixes [_ ∈ y ∷ []]. *)
        || e.defer_local_types && (not e.shadowing) && e.compile_time = 0
           && Option.is_none field_modules
  in
  let mark = Core.meta_count e.core in
  let global = Core.global e.core id in
  let target = ref global.Core.type_value in
  for slot = 0 to ctx.Context.level - 1 do
    target :=
      Session.instantiate_pi e !target
        (Context.slot_value e.Session.core ctx slot)
  done;
  (* A local function with signature [_] can acquire its telescope
     from a later use. A constructor split on the unknown domain of
     [_ → _] likewise needs that use before trying the first clause.
     With no leading arguments a local with-clause still splits a
     scrutinee and needs the sort of the inferred motive. *)
  let pending_telescope =
    Option.is_none field_modules
    && e.defer_local_types && (not e.shadowing) && (not e.irrelevant_body)
    && e.compile_time = 0
    && Option.is_some e.postponed_definitions
    && (match nodes with
       | node :: _ ->
           node.Session.patterns <> []
           || node.withs <> []
              && Options.cubical e.options = `Full
              && Options.two_level e.options
       | [] -> false)
    &&
    match Core.force e.core !target with
    | Core.VFlex _ -> true
    | Core.VDef _ as path when Options.cubical e.options = `Full -> (
        (* Untyped lambda endpoints leave the carrier open. A later use
           can decide whether the next pattern binds an ordinary argument
           or another interval. Retry the whole clause with its boundaries. *)
        match (nodes, Session.path_type e path) with
        | ( { Session.patterns = first :: second :: _; _ } :: _,
            Some (_, family, _, _) )
          when first.Session.visibility = Core.Explicit
               && second.Session.visibility = Core.Explicit -> (
            Core.tick e.core;
            let result =
              Core.apply e.core family (Core.VRigid (ctx.level, []))
            in
            match Core.force e.core result with
            | Core.VFlex _ -> true
            | _ -> false)
        | _ -> false)
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, domain, body)
      when (match nodes with
           | { Session.patterns = _ :: _ :: _; _ } :: _ -> true
           | {
               Session.patterns =
                 [
                   {
                     Session.visibility = Core.Explicit;
                     Session.pattern = Session.P_con _;
                     _;
                   };
                 ];
               Session.where_ = Some (Parse.Local_where _);
               _;
             }
             :: _ ->
               (* A local helper can eliminate a path projected from the
                  split argument even if no interval was bound on this
                  left-hand side. Wait for the enclosing use to determine
                  the family before checking the helper. *)
               true
           | _ -> false)
           && pending_path_domain e ctx domain body ->
        (* A path clause may use a field of this argument to determine
           whether an application in its body eliminates a path or a Pi.
           Let the enclosing use constrain the domain before splitting. *)
        true
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, domain, _)
      when pending_record_split e ctx domain nodes ->
        true
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, domain, _)
      when Options.cubical e.options = `Full -> (
        match nodes with
        | {
            Session.patterns = { Session.pattern = Session.P_con _; _ } :: _;
            _;
          }
          :: _ -> (
            match Core.force e.core domain with
            | Core.VFlex _ -> true
            | _ ->
                (* A fibrant split also needs the sort of its motive.
                   The enclosing expression can supply the missing result
                   before the ordinary split and coverage checks run. *)
                let rec pending_result level type_ =
                  match Core.force e.core type_ with
                  | Core.VFlex _ -> true
                  | Core.VPi (_, _, body) ->
                      Core.tick e.core;
                      pending_result (level + 1)
                        (Core.instantiate e.core body (Core.VRigid (level, [])))
                  | _ -> false
                in
                Options.two_level e.options && pending_result ctx.level !target)
        | _ -> false)
    | _ -> false
  in
  (* A postponed helper could publish its module outside its field
     group. Keep helpers with named clauses in the group's scope.
     A projected with-clause must also discharge its endpoints before
     returning to the field planner. *)
  let postpone =
    boundaries = []
    && (postpone || pending_telescope)
    && Option.is_none field_modules
  in
  let rows =
    List.map
      (fun node ->
        {
          Session.rhs =
            {
              Session.node;
              Session.rewrites = node.Session.rewrites;
              Session.inline_names = [];
            };
          Session.active = [];
          Session.bindings = [];
          Session.dots = [];
          Session.inexact = false;
          Session.erased_pattern = false;
          Session.rest = node.patterns;
          Session.trailing;
        })
      nodes
  in
  e.nesting <- e.nesting + 1;
  let outer_modules = e.clause_modules in
  e.clause_modules <-
    (match field_modules with None -> [] | Some modules -> !modules);
  let p =
    {
      Session.ctx;
      Session.flexible = ctx.level;
      Session.with_fixed_slots = [];
      Session.target = !target;
      Session.rows;
      Session.exposed = [];
      Session.inherited = [];
      Session.owner = id;
      Session.owner_token = token;
      Session.boundaries;
    }
  in
  let compile_here () =
    if pending_telescope then
      raise (Clauses.Stuck_split (token, "undetermined function type"));
    Clauses.check_absurd_clauses ~postpone e p;
    let tree = compile_clause_bodies ~postpone ~parameters:ctx.level e p in
    check_unreachable_clauses ~postpone e p;
    tree
  in
  let compile () =
    match written_in with
    | None -> compile_here ()
    | Some written -> in_scope e written compile_here
  in
  let finish tree =
    finish_function ~field_modules ~defer_metas e ctx id token nodes mark
      outer_modules tree
  in
  if not postpone then finish (compile ())
  else
    let obligations = e.obligations
    and instances = e.instance_obligations
    and constructors = e.constructor_obligations
    and captures = e.termination_captures
    and where_prefix = e.where_prefix
    and sizes = !(e.size_constraints) in
    match Core.undo_on_error e.core compile with
    | tree -> finish tree
    | exception Clauses.Stuck_split (stuck_token, message) ->
        e.obligations <- obligations;
        e.instance_obligations <- instances;
        e.constructor_obligations <- constructors;
        e.termination_captures <- captures;
        e.where_prefix <- where_prefix;
        e.size_constraints := sizes;
        e.clause_modules <- outer_modules;
        e.nesting <- e.nesting - 1;
        e.postponed_definitions <-
          Some
            ({
               Session.definition = id;
               Session.definition_ctx = ctx;
               Session.written_in = written;
               Session.definition_token = token;
               Session.clauses = List.map copy_clause nodes;
               Session.trailing;
               Session.open_before = signature_open_count e id;
               Session.stuck = (stuck_token, message);
             }
            :: Option.value e.postponed_definitions ~default:[])

and finish_function ~field_modules ~defer_metas e ctx id token nodes mark
    outer_modules tree =
  let clause_modules = e.Session.clause_modules in
  e.clause_modules <- outer_modules;
  e.nesting <- e.nesting - 1;
  (match Patterns.unused_node nodes with
  | Some node ->
      Session.fail e node.Session.token
        "this clause is unreachable and was not checked"
  | None -> ());
  check_catchalls e id nodes;
  (* The enclosing definition's mark also covers its where declarations. *)
  let also = signature_ranges e id in
  (* At a nested point such as node (node x), the outer clause can
     run during splitting. The inner call still waits for this tree.
     Only the final transparent definition can close its group here. *)
  let defer = declaration_deferral e ~defer_metas in
  let wait_for =
    match e.pending with
    | [ (owner, _) ]
      when owner = id
           && Core.postponed e.core <> []
           && e.nesting = 0 && e.deferred = [] && defer = None
           && not (Session.Ids.mem e.session.seals id) ->
        let rec higher = function
          | Core.Bind rest | Core.Bound (_, rest) -> higher rest
          | Core.Split { data; branches; _ } ->
              (* The coordinate may live in a record field. Its first
                 face can wait for a split on the next field. *)
              Session.Ids.mem e.session.higher_inductive data
              || Iarray.exists
                   (function
                     | Some (_, branch) ->
                         Core.tick e.core;
                         higher branch
                     | None -> false)
                   branches
          | _ -> false
        in
        (* In a mixed copattern branch, the proof of a field may
           mention an earlier field through the owner's applied name.
           Keep the same final conversion check after termination. *)
        let mixed (node : Session.node) =
          match node.Session.body with
          | Some { form = Parse.Ext_lambda (_, { patterns; _ } :: _); _ } ->
              (* Mixed branches move trailing arguments of the receiver
                 before the projection in the field clause. *)
              List.exists
                (fun (pattern : Parse.expr) ->
                  Core.tick e.core;
                  match pattern.form with Parse.Dot _ -> true | _ -> false)
                patterns
          | _ -> false
        in
        if higher tree || List.exists mixed nodes then Some id else None
    | _ -> None
  in
  (* [?m (fst (go k)) = n] can prune its argument when [go] splits
     on [k], but it can also reduce to a constructor. Keep the equation
     until the missing clauses decide, without assuming neutrality. *)
  let pending_argument = function
    | Core.EApp operand -> (
        Core.tick e.core;
        match Core.force e.core (Core.force_operand e.core operand) with
        | Core.VBlocked (head, Core.EProj _ :: _, blocker) ->
            head >= 0 && head <> id
            && blocker = Core.undefined head
            && Session.is_pending e head
        | _ -> false)
    | _ -> false
  in
  let blocked = function
    | Core.VFlex (_, spine) -> List.exists pending_argument spine
    | _ -> false
  in
  (* Only the last transparent owner can supply its own pending
     telescope. Retry the declaration's full range at group closure,
     before termination inspects the instantiated clauses. *)
  let waits_for_body () =
    match e.pending with
    | [ (owner, _) ]
      when owner = id && e.deferred = []
           && Options.cubical e.options = `None
           && not (Session.Ids.mem e.session.seals id) ->
        List.exists
          (fun (eq : Core.postponed) ->
            Core.tick e.core;
            match (eq.left, eq.right) with
            | Core.VBlocked (head, _, blocker), Core.VPi _ ->
                head = id && blocker = Core.undefined id && not eq.guarded
            | _ -> false)
          (Core.postponed e.core)
    | _ -> false
  in
  if
    e.nesting = 0 && defer = None
    && Option.is_none e.cumulative_mutual
    && Core.postponed e.core <> []
    && (waits_for_body ()
       || mutual_block_open e [ id ]
          && List.exists
               (fun (eq : Core.postponed) ->
                 Core.tick e.core;
                 (not eq.guarded) && (blocked eq.left || blocked eq.right))
               (Core.postponed e.core))
  then (
    Metas.finish_declaration ~defer:true e mark;
    e.deferred <-
      (id, mark, Core.meta_count e.core)
      :: List.fold_left
           (fun acc (first, limit) -> (id, first, limit) :: acc)
           e.deferred also)
  else Metas.finish_declaration ?wait_for ?defer e mark ~also;
  install_function e id ctx.Context.level tree;
  (match tree with Core.Body _ -> Session.capture_let_value e id | _ -> ());
  (match field_modules with
  | Some modules -> modules := clause_modules
  | None ->
      List.iter
        (fun (token, name, contents, public) ->
          Imports.install_where e token name contents ~public)
        (List.rev clause_modules));
  e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
  e.group <- (id, token) :: e.group;
  end_group e;
  (* Termination and positivity must succeed before using the clauses.
     All holes are already accounted for. Do not solve any by unfolding. *)
  if wait_for <> None then
    let rec discharge () =
      match Core.postponed e.core with
      | [] -> ()
      | eq :: rest ->
          Core.tick e.core;
          if not (Core.convertible e.core eq.Core.level eq.left eq.right) then
            Session.fail e eq.origin "unsolved constraint";
          e.core.postponed <- rest;
          discharge ()
    in
    discharge ()

(* Check the definitions that wait for their signatures again: those whose
   signatures have fewer open metavariables, or all of them when the block
   ends, [final]. A definition that is still stuck then reports its split.
   As in upstream, where the metavariables of a mutual block are frozen
   when it ends, a definition waits only while another function of the
   block is declared without its clauses. *)
let retry_postponed_definitions ~final e =
  match e.Session.postponed_definitions with
  | None | Some [] -> ()
  | Some waiting -> (
      let final =
        final
        || (not e.defer_local_types)
           && not
                (mutual_block_open e
                   (List.map
                      (fun waiting -> waiting.Session.definition)
                      waiting))
      in
      let ready =
        List.filter
          (fun waiting ->
            final
            || signature_open_count e waiting.Session.definition
               < waiting.open_before)
          waiting
      in
      match ready with
      | [] -> ()
      | _ ->
          e.postponed_definitions <-
            Some
              (List.filter (fun other -> not (List.memq other ready)) waiting);
          List.iter
            (fun waiting ->
              let check () =
                define_function ~trailing:waiting.Session.trailing
                  ~written_in:waiting.written_in e waiting.definition_ctx
                  waiting.definition waiting.definition_token waiting.clauses
              in
              if final then (
                let outer = e.postponed_definitions in
                e.postponed_definitions <- None;
                Fun.protect check ~finally:(fun () ->
                    e.postponed_definitions <- outer))
              else check ())
            (List.rev ready))

(* As Agda's [letToAbstract], [let f x {y} = e] without a signature binds
   [f] to [λ x {y} → e], whose binders have unknown types. A variable stays
   a binder; any other pattern takes its argument apart as a lambda's
   pattern binder does. *)
let lambda_binders e ctx (arguments : Parse.expr Mixfix.tree list) =
  let binding visibility (inner : Parse.expr) : Parse.binding =
    let names, pattern =
      match inner.form with
      | Parse.Named _ -> Session.fail e inner.first "not a valid let binding"
      | _ -> (
          match Patterns.pattern_of e ctx inner with
          | Session.P_var (_, token) -> ([ token ], None)
          | _ -> ([], Some inner))
    in
    {
      visibility;
      names;
      type_ = None;
      irrelevant = false;
      erasure = None;
      tactic = None;
      pattern;
      local = None;
    }
  in
  Operators.lambda_names e
    (List.map
       (function
         | Mixfix.Leaf { Parse.form = Parse.Braces inner; _ } ->
             binding Parse.Implicit inner
         | Mixfix.Leaf { Parse.form = Parse.Double_braces inner; _ } ->
             binding Parse.Instance inner
         | Mixfix.Leaf atom -> binding Parse.Explicit atom
         | tree ->
             Session.fail e
               (Operators.tree_token e tree)
               "not a valid let binding")
       arguments)

(* Agda's [checkMacroType]: the last argument of a macro is the hole, of
   type [Term], and its result is [TC ⊤]. *)
let check_macro_type e token id =
  let term_type = Quotation.tactic_type e token in
  let rec last level type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, domain, closure) -> (
        let codomain =
          Core.instantiate e.core closure (Core.VRigid (level, []))
        in
        match Core.force e.core codomain with
        | Core.VPi _ -> last (level + 1) codomain
        | _ -> (level, Core.VPi (binder, domain, closure)))
    | other -> (level, other)
  in
  let level, result = last 0 (Core.global e.core id).Core.type_value in
  let expected = Core.eval e.core [] term_type in
  match Core.equate e.core level result expected with
  | () -> ()
  | exception Core.Mismatch ->
      Session.fail e token "Result type of a macro must be Term → TC ⊤"

(* A signature and an inferred definition both introduce a type for
   subsequent declarations. A where helper has a deeper nesting than
   its enclosing block. Local instances are registered separately. *)
let register_definition e ctx token id =
  (match e.Session.macro_block with
  | Some nesting when nesting = e.nesting ->
      check_macro_type e token id;
      Session.Ids.replace e.session.macros id ()
  | _ -> ());
  match e.instance_block with
  | Some nesting when nesting = e.nesting ->
      e.instance_declared <- id :: e.instance_declared;
      Instances.register ~prefix:ctx.Context.level e token id
  | _ -> ()

(* Register each let variable before a sibling can quote it. Only a
   simple body is transparent to termination, as in Agda's substitution
   of let values. A function matching a record stays a call. *)
let register_let e id =
  let kind =
    match (Core.global e.Session.core id).Core.definition with
    | Core.Function { Core.tree = Some tree; _ } when Termination.inlinable tree
      ->
        Session.Ids.replace e.session.inline id ();
        Session.Inline_let
    | _ -> Session.Pattern_let
  in
  Session.Ids.replace e.session.let_values id kind

let infer_definition ?(arguments = []) e ctx name token (clause : Parse.clause)
    =
  match clause.rhs with
  | Some rhs ->
      let mark = Core.meta_count e.Session.core in
      let infer ctx =
        (* The inferred owner has no signature in scope while its where
           declarations are checked. Check its name in their scope too. *)
        if Option.is_some clause.where_ && name <> "_" then
          Session.fresh e token name Session.Definition;
        match arguments with
        | []
          when e.defer_local_types && (not e.shadowing)
               && Options.cubical e.options = `Full
               &&
               match rhs.form with
               | Parse.Lambda
                   ( { type_ = None; visibility = Explicit; pattern = None; _ }
                     :: _,
                     _ ) ->
                   true
               | _ -> false ->
            let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
            (Expression.check e ctx rhs expected, expected)
        | [] -> Expression.infer e ctx rhs
        | arguments ->
            Expression.infer_lambda e ctx token
              (lambda_binders e ctx arguments)
              rhs
      in
      let term, type_ =
        match clause.where_ with
        | Some _ when e.shadowing ->
            Session.fail e token "not a valid let binding"
        | Some (Parse.Local_where declarations) ->
            e.hooks.local_block e ctx declarations infer
        | Some (Parse.Named_where module_) ->
            e.hooks.named_where e ~public:(not e.private_) ~defer_export:false
              ~outer:ctx.Context.level ctx module_ infer
        | None -> infer ctx
      in
      Metas.finish_declaration
        ?defer:(declaration_deferral e ~defer_metas:false)
        e mark;
      let id = Session.add_function e ctx name (Session.quote e ctx type_) in
      register_definition e ctx token id;
      if e.compile_time > 0 then Session.Ids.replace e.session.erased id ();
      if not e.shadowing then remember_captures e id ctx;
      install_function e id ctx.level (Core.Body term);
      Session.capture_let_value e id;
      if e.shadowing && name <> "_" then register_let e id;
      if name <> "_" then
        Session.declare e name (Session.global_entity id ctx.level 0);
      e.group <- (id, token) :: e.group;
      end_group e;
      id
  | None -> Session.fail e token ("missing type signature for " ^ name)

(* [let (a , b) = e]: the value is taken apart by the constructor of a
   record with eta-equality, which cannot fail to match; the names are
   definitions that project it. *)
let pattern_binding e (ctx : Session.ctx) token (clause : Parse.clause) =
  let mark = Core.meta_count e.Session.core in
  let term, type_ = Expression.infer e ctx (Option.get clause.rhs) in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  (* The body can determine arguments of a record used in a local pattern. *)
  Metas.finish_declaration
    ?defer:(declaration_deferral e ~defer_metas:false)
    e mark;
  e.auxiliaries <- e.auxiliaries + 1;
  let value =
    Session.add_function e ctx
      (Printf.sprintf "let-%d" e.auxiliaries)
      (Session.quote e ctx type_)
  in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Core.Bind tree)
  in
  Session.install e value (bound ctx.Context.level (Core.Body term));
  Session.capture_let_value e value;
  let before = e.defined in
  Binders.bind_pattern e ctx
    (Operators.tree_of ~sections:false ~constructors:true e ctx clause.lhs)
    (fst (Heads.global_reference e ctx value ctx.level))
    type_;
  let rec register = function
    | names when names == before -> ()
    | name :: rest ->
        (match Scope.find e.scope name with
        | Some { entity = Session.Global { id; _ }; _ } -> register_let e id
        | _ -> raise (Core.Internal "let pattern variable"));
        register rest
    | [] -> raise (Core.Internal "let pattern scope")
  in
  register e.defined;
  ignore token

(* Define a function from its clauses. Clauses that project the result
   define it field by field, each field as a function of its own. *)
let rec define_group ?(allow_named = true) ?(defer_metas = false)
    ?(path_field = false) ?field_modules e ctx id name head mine =
  let projected = List.exists Copatterns.projected mine in
  (* A result family stuck on a neutral argument can expose its record
     only after a constructor split. Require a written split so checking
     the resulting projection lambda cannot repeat the same problem. *)
  let split_before_projection () =
    let rec splits = function
      | Session.P_con ([ id ], children, _) ->
          Core.tick e.Session.core;
          (not
             (Core.eta_record e.core (Session.constructor_of e id).Core.datatype))
          || List.exists
               (fun (child : Session.arg_pattern) -> splits child.pattern)
               children
      | _ -> false
    in
    let possible_split = function
      | Mixfix.Leaf { Parse.form = Paren _ | Braces _ | Double_braces _; _ } ->
          true
      | _ -> false
    in
    match mine with
    | (_, _, Patterns.Lhs_field (Patterns.Lhs_name (_, _, args), _, _, _)) :: _
      when List.exists possible_split args -> (
        let target = ref (Core.global e.Session.core id).Core.type_value in
        for slot = 0 to ctx.Context.level - 1 do
          target :=
            Session.instantiate_pi e !target
              (Context.slot_value e.Session.core ctx slot)
        done;
        match Copatterns.open_result e ctx !target with
        | _, Core.VDef (data, _) -> Copatterns.branch_fields e ctx data mine
        | _, Core.VBlocked (family, _ :: _, blocker)
          when blocker = Core.rigid && family >= 0 -> (
            match Core.global e.core family with
            | { Core.definition = Core.Function _; sealed = false; _ } ->
                List.exists
                  (fun arg ->
                    possible_split arg
                    && splits
                         (Patterns.argument_pattern e ctx arg).Session.pattern)
                  args
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  if
    (not projected)
    || List.exists
         (function _, _, Patterns.Lhs_name _ -> true | _ -> false)
         mine
    || split_before_projection ()
  then (
    let mine =
      if projected then Copatterns.mixed_branches e ctx mine else mine
    in
    if not e.Session.shadowing then remember_captures e id ctx;
    define_function ?field_modules ~defer_metas
      ~trailing:
        (if e.Session.shadowing then Session.Let_binding else Session.As_written)
      e ctx id head
      (Patterns.build_nodes ~allow_named e ctx name mine None))
  else
    let mark = Core.meta_count e.core in
    let missing, boundaries, parts =
      Copatterns.plan ~path_field e ctx id name head mine
    in
    (* A later field can determine an implicit argument of an earlier
       field, as when an identity law fixes the arguments of composition.
       Check every helper now and require all its metas at the enclosing
       declaration's mark, after all fields and any path faces. *)
    (* Helpers are allocated in telescope order. A reordered or
       interleaved field must still discharge its constraints while
       the later clauses of its dependencies are hidden. *)
    let rec ordered (parts : Copatterns.part list) =
      match parts with
      | earlier :: (later :: _ as rest) ->
          earlier.auxiliary < later.auxiliary
          && earlier.last < later.first && ordered rest
      | _ -> true
    in
    let defer = boundaries <> [] || ordered parts in
    (* Field helpers group clauses out of source order. Share the
       pending modules across helpers so [Clauses.finish_in_scope]
       still checks source tokens before admitting a sibling. *)
    let named =
      Option.is_none field_modules
      && allow_named
      && List.exists
           (fun (_, (clause : Parse.clause), _) ->
             match clause.where_ with
             | Some (Parse.Named_where _) -> true
             | _ -> false)
           mine
    in
    let field_modules = if named then Some (ref []) else field_modules in
    let by_clause = ref [] in
    Copatterns.define e id parts (fun (part : Copatterns.part) ->
        match boundaries with
        | [ face ]
          when face.later = 0 && (not part.irrelevant)
               && not (List.exists Copatterns.projected part.clauses) ->
            let nodes =
              Patterns.build_nodes ~allow_named e ctx part.name part.clauses
                None
            in
            let faces =
              Copatterns.clause_boundaries e ~outer:ctx.Context.level face part
                nodes
            in
            define_function ?field_modules ~defer_metas:defer ~boundaries:faces
              ~trailing:
                (if e.shadowing then Session.Let_binding else Session.As_written)
              e ctx part.auxiliary part.token nodes;
            if faces <> [] then by_clause := part.auxiliary :: !by_clause
        | _ ->
            define_group ?field_modules ~allow_named ~defer_metas:defer
              ~path_field:(path_field || boundaries <> [])
              e ctx part.auxiliary part.name part.token part.clauses);
    Copatterns.refute_missing e head missing;
    List.iter
      (fun (face : Session.Record_boundary.t) ->
        let face = { face with by_clause = !by_clause } in
        if Session.Ids.mem e.session.coinductive face.record then
          e.coinductive_faces <- (head, face) :: e.coinductive_faces
        else Copatterns.check_boundary e head face)
      boundaries;
    let own, others =
      List.partition (fun (other, _, _) -> other = id) e.deferred
    in
    e.deferred <- others;
    Metas.finish_declaration
      ?defer:(declaration_deferral e ~defer_metas)
      e mark
      ~also:(List.map (fun (_, first, limit) -> (first, limit)) own);
    (match field_modules with
    | Some modules when named ->
        let public = Clauses.public_owner e id in
        List.iter
          (fun (token, name, contents, _) ->
            Imports.install_where e token name contents
              ~public:(public || Option.is_none name))
          (List.stable_sort
             (fun (a, _, _, _) (b, _, _, _) -> Int.compare a b)
             !modules)
    | _ -> ());
    e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
    e.group <- (id, head) :: e.group;
    end_group e

let let_pattern e ctx name lhs (clause : Parse.clause) =
  e.Session.shadowing && clause.withs = [] && clause.rewrites = []
  && clause.using_ = [] && clause.with_patterns = [] && clause.where_ = None
  && clause.rhs <> None
  &&
  (* A bare name can shadow a pattern synonym in a local definition. *)
  match (Scope.find e.scope name, lhs) with
  | Some { entity = Session.Constructors _; _ }, _
  | Some { entity = Session.Synonym _; _ }, Patterns.Lhs_name (_, _, _ :: _) ->
      Context.lookup ctx name < 0
  | _ -> false

(* Scope declarations are prepended to [defined]. Hide only the new names
   that shadow context variables, and preserve their slots for references. *)
let after_let_group e ctx before =
  if not e.Session.shadowing then ctx
  else
    let rec shadows hidden = function
      | names when names == before -> Context.hide hidden ctx
      | name :: names ->
          let hidden =
            if Context.lookup ctx name < 0 then hidden else name :: hidden
          in
          shadows hidden names
      | [] -> raise (Core.Internal "let declaration scope")
    in
    shadows [] e.defined

(* As in Agda's [LetDef], a function bound by a let has one clause, without
   [with], [rewrite], or [where], and with a right-hand side. Its patterns
   become lambda binders: absurd, dot, and literal patterns are not valid
   let bindings, and a constructor pattern must be a record pattern
   (ShouldBeRecordPattern). *)
let let_function e ctx head (clauses : (int * Parse.clause * Patterns.lhs) list)
    =
  let record_constructor id =
    match (Core.global e.Session.core id).Core.definition with
    | Core.Constructor { Core.datatype; _ } -> (
        match Session.datatype_of e datatype with
        | Some info -> info.Core.record
        | None -> false)
    | _ -> false
  in
  let rec binder = function
    | Session.P_var _ | Session.P_wild -> ()
    | Session.P_as (_, _, inner) -> binder inner
    | Session.P_con (ids, arguments, token)
    | Session.P_forced (ids, arguments, token) ->
        if not (List.for_all record_constructor ids) then
          Session.fail e token
            "a let-bound function can match only on a record constructor";
        List.iter
          (fun (argument : Session.arg_pattern) ->
            binder argument.Session.pattern)
          arguments
    | Session.P_literal (_, token) | Session.P_absurd token ->
        Session.fail e token "not a valid let binding"
    | Session.P_dot (expr : Parse.expr) ->
        Session.fail e expr.first "not a valid let binding"
  in
  match clauses with
  | [ (_, clause, Patterns.Lhs_name (_, _, arguments)) ]
    when clause.withs = [] && clause.rewrites = [] && clause.using_ = []
         && clause.with_patterns = [] && clause.where_ = None
         && clause.rhs <> None ->
      List.iter
        (fun tree ->
          match (Patterns.argument_pattern e ctx tree).Session.pattern with
          | Session.P_as (_, token, _) ->
              (* Agda names the binder after the as-pattern and binds the
                 pattern inside it again, and the two disagree. *)
              Session.fail e token
                "an as-pattern cannot name an argument of a let-bound function"
          | pattern -> binder pattern)
        arguments
  | _ -> Session.fail e head "not a valid let binding"

(* A completed let can be shadowed by a later binding in the same
   block. Keep the old value in scope for the new right-hand side.
   A signature will install its own name before checking its clause,
   so remember the displaced binding for that check. *)
let shadow_completed_let e name ~signature =
  if e.Session.shadowing && Session.Spellings.mem name e.declared then
    match Scope.find e.scope name with
    | Some ({ entity = Session.Global { id; _ }; _ } as entry)
      when Session.Ids.mem e.session.let_values id ->
        e.declared <- Session.Spellings.remove name e.declared;
        if signature then e.let_outer <- Scope.add e.let_outer name entry
    | _ -> ()

let rec define_clauses e ctx clauses (on_anonymous @ local) =
  match clauses with
  | [] -> ()
  | (token, (clause : Parse.clause), first) :: following -> (
      let before = e.Session.defined in
      match Patterns.lhs_root first with
      | None -> Session.fail e token "an ellipsis needs a preceding with clause"
      | Some (name, head) when let_pattern e ctx name first clause ->
          (* Each binding expands its own pattern synonyms before the
             record and relevance checks, even with the same head. *)
          pattern_binding e ctx head clause;
          if following <> [] then
            define_clauses e
              (after_let_group e ctx before)
              following on_anonymous
      | Some (name, head) ->
          let pending = function_of e name in
          (* A signed let groups all of its clauses and must have exactly
             one. Consecutive inferred bindings are independent. *)
          let separate =
            match first with
            | Patterns.Lhs_name ("_", _, []) -> true
            | _ -> e.shadowing && Option.is_none pending
          in
          let rec own taken = function
            | ((_, (clause : Parse.clause), lhs) as entry) :: rest
              when match Patterns.lhs_root lhs with
                   | None -> true
                   | Some (other, _) ->
                       String.equal other name
                       && ((not separate) || taken = []
                         || clause.with_patterns <> []) ->
                own (entry :: taken) rest
            | rest -> (List.rev taken, rest)
          in
          let mine, rest = own [] clauses in
          (match pending with
          | Some id ->
              if e.shadowing then let_function e ctx head mine;
              (* A let is not recursive: as Agda's [letToAbstract] unbinds
                 it, a let-bound function's own name stands in its clauses
                 for what it stood for around the let. *)
              let own = e.scope in
              if e.shadowing then
                e.scope <-
                  (match Scope.find e.let_outer name with
                  | Some entry -> Scope.add own name entry
                  | None -> Scope.remove own name);
              let outer = e.irrelevant_body
              and captured = e.captured_patterns in
              let irrelevant = Session.Ids.mem e.session.irrelevant id in
              if irrelevant then e.irrelevant_body <- true;
              (* Agda checks a dotted let's value under the binding's
                 modality. Only variables already in scope become relevant.
                 The value's own binders keep their declared relevance. *)
              let body_ctx =
                if e.shadowing && irrelevant then (
                  e.captured_patterns <- Core.global_count e.core;
                  let binders =
                    List.map
                      (fun (b : Core.binder) ->
                        if b.Core.irrelevant then
                          { b with Core.irrelevant = false }
                        else b)
                      ctx.Context.binders
                  in
                  { ctx with Context.binders })
                else ctx
              in
              (* The clauses of an erased definition are checked in
                 compile-time mode. *)
              Fun.protect
                ~finally:(fun () ->
                  e.irrelevant_body <- outer;
                  e.captured_patterns <- captured)
                (fun () ->
                  Session.erased_position e
                    (Session.Ids.mem e.session.erased id) (fun () ->
                      checking_body e id (fun () ->
                          define_group e body_ctx id name head mine)));
              (if e.shadowing then
                 match Scope.find own name with
                 | Some entry ->
                     register_let e id;
                     e.defined <- name :: e.defined;
                     e.scope <- Scope.add e.scope name entry
                 | None -> ());
              if name = "_" then on_anonymous head id
          | None -> (
              shadow_completed_let e name ~signature:false;
              if Session.Spellings.mem name e.declared then
                Session.fail e head ("duplicate definition of " ^ name)
              else if
                (match first with
                | Patterns.Lhs_name (_, _, []) -> true
                | _ -> false)
                && List.length mine = 1
                && clause.withs = [] && clause.rewrites = []
                && clause.using_ = [] && clause.with_patterns = []
              then (
                if e.sealing <> Session.Transparent && not e.shadowing then
                  missing_sealed_signature e head name;
                if name <> "_" then Session.fresh e head name Session.Definition;
                let id = infer_definition e ctx name head clause in
                if name = "_" then on_anonymous head id)
              else
                match first with
                | Patterns.Lhs_name (_, _, (_ :: _ as arguments))
                  when e.shadowing && name <> "_" && List.length mine = 1 ->
                    let_function e ctx head mine;
                    Session.fresh e head name Session.Definition;
                    ignore
                      (infer_definition ~arguments e ctx name head clause : int)
                | _ -> Session.fail e head ("missing type signature for " ^ name)
              ));
          if rest <> [] then
            define_clauses e (after_let_group e ctx before) rest on_anonymous)

(* A dotted signature declares an irrelevant definition: its clauses are
   checked as irrelevant, and it can only be used in irrelevant positions. *)
(* A [@(tactic t)] attribute belongs to a field or a function type's binder;
   agx refuses it on any other declaration. *)
let refuse_tactic e = function
  | None -> ()
  | Some (tactic : Parse.expr) ->
      Session.unsupported e tactic.first
        "a tactic attribute outside a record's fields"

let declare_signature ?(irrelevant = false) ?(erased = false)
    ?(declared = ignore) e ctx ~postulate name (type_ : Parse.expr) =
  let mark = Core.meta_count e.Session.core in
  (* Like upstream, what a type signature declares, such as a
     pattern-matching lambda, does not belong to an opaque block. *)
  let sealing = e.sealing in
  (match sealing with
  | Session.Sealing_opaque _ -> e.sealing <- Session.Transparent
  | _ -> ());
  let check_size_postulate =
    postulate && ctx.Context.level > 0 && Sizes.active e
  in
  let fresh_sizes = !(e.size_constraints) = [] in
  let term, sort, _ =
    let outer = e.core.Core.signature_mark in
    if e.defer_local_types && sealing <> Session.Transparent && not postulate
    then e.core.signature_mark <- mark;
    Fun.protect
      ~finally:(fun () ->
        e.sealing <- sealing;
        e.core.signature_mark <- outer)
      (fun () ->
        Generalization.signature ~sorts:check_size_postulate e ctx type_)
  in
  if not postulate then (
    (* Patterns must see the sizes inferred from the whole signature.
       Local definitions can still learn bounds from their enclosing body. *)
    if
      fresh_sizes && e.nesting = 0
      && !(e.size_constraints) <> []
      && Core.postponed e.core = []
    then Sizes.solve ~signature:mark e ~default:false;
    Sizes.default_signature e mark);
  (* A clause can determine its local assumptions as well as its own
     signature. The enclosing check owns their metavariable range.
     A size postulate still needs a known sort at this boundary. *)
  Metas.finish_declaration
    ~defer:((not postulate) || (e.defer_local_types && not check_size_postulate))
    e mark;
  if check_size_postulate && sort = Core.VSize_universe then
    Session.fail e name "cannot postulate a size in a parameterized module";
  let limit = Core.meta_count e.core in
  let anonymous = (Lex.token e.tokens name).#kind = Lex.Underscore in
  let spelling = if anonymous then "_" else Session.text e name in
  if not anonymous then (
    shadow_completed_let e spelling ~signature:true;
    Session.fresh e name spelling Session.Definition);
  if e.sealing <> Session.Transparent && (not postulate) && limit > mark then
    for meta = mark to limit - 1 do
      if not (Core.meta_solved e.core meta || Core.meta_frozen e.core meta) then
        missing_sealed_signature e name spelling
    done;
  let id = Session.add_function e ctx spelling term in
  if irrelevant then Session.Ids.replace e.session.irrelevant id ();
  (* In compile-time mode every new definition is erased, as in Agda's hard
     compile-time mode. *)
  if erased || e.compile_time > 0 then
    Session.Ids.replace e.session.erased id ();
  if postulate then (
    Session.Ids.remove e.session.seals id;
    (Core.global e.core id).Core.definition <- Core.Axiom;
    Option.iter
      (Positivity.declare_polarities e name id ~prefix:ctx.level)
      (Session.Names.find_opt spelling e.polarity_pragmas))
  else (
    e.pending <- (id, name) :: e.pending;
    if limit > mark then e.deferred <- (id, mark, limit) :: e.deferred);
  (* [_ : T] followed by [_ = e] checks a term without naming it. *)
  if not anonymous then
    (* A let signature names the upcoming clause, but the old context
       variable remains visible until the right-hand side is checked. *)
    Session.declare
      ~hide:((not e.shadowing) || postulate)
      e spelling
      (Session.global_entity id ctx.level 0);
  declared id

let declare_variable e (ctx : Session.ctx) ~visibility ~irrelevant ~erased name
    (type_ : Parse.expr) =
  let session = e.Session.session in
  if session.Session.generalizable_count = Array.length session.generalizables
  then (
    let capacity = max 16 (2 * session.generalizable_count) in
    let grown =
      Array.make capacity
        {
          Session.variable = "";
          Session.variable_tokens = e.tokens;
          Session.variable_path = e.path;
          Session.variable_scope = Scope.empty ();
          Session.variable_level = 0;
          Session.variable_names = [];
          Session.variable_telescope = [];
          Session.variable_type = type_;
          Session.variable_binder = Core.explicit "";
        }
    in
    Array.blit session.generalizables 0 grown 0 session.generalizable_count;
    session.generalizables <- grown);
  let index = session.generalizable_count in
  session.generalizables.(index) <-
    {
      Session.variable = Session.text e name;
      Session.variable_tokens = e.tokens;
      Session.variable_path = e.path;
      Session.variable_scope = e.scope;
      Session.variable_level = ctx.Context.level;
      Session.variable_names = ctx.names;
      Session.variable_telescope = ctx.telescope;
      Session.variable_type = type_;
      Session.variable_binder =
        {
          (Core.explicit (Session.text e name)) with
          Core.visibility;
          Core.irrelevant;
          Core.erased;
        };
    };
  session.generalizable_count <- index + 1;
  Session.fresh e name (Session.text e name) Session.Definition;
  Session.declare e (Session.text e name) (Session.Generalizable index)
