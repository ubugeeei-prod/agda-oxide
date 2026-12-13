open Core
open Context
open Session
open Metas
open Patterns
open Generalization

let function_of e name =
  if String.equal name "_" then
    Option.map fst
      (List.find_opt
         (fun (_, token) -> (Lex.token e.tokens token).#kind = Lex.Underscore)
         e.pending)
  else
    match Scope.find e.scope name with
    | Some { entity = Global { id; _ }; _ } when is_pending e id -> Some id
    | _ -> None

(* Termination sees through abstract and opaque blocks. A standalone
   NON_TERMINATING function stays sealed, so it has no tree to traverse.
   Reject larger groups until their entire unfolding policy is known. *)
let end_group e =
  if e.pending = [] && e.nesting = 0 && e.group <> [] then (
    let group = e.group in
    e.group <- [];
    let disclosed =
      List.filter_map
        (fun (id, token) ->
          match Ids.find_opt e.session.seals id with
          | Some { owner = Non_terminating; _ } ->
              if List.compare_length_with group 1 <> 0 then
                unsupported e token "NON_TERMINATING in a mutual group";
              None
          | Some seal when (Core.global e.core id).sealed ->
              disclose e id seal;
              Some id
          | _ -> None)
        group
    in
    e.session.shown <- disclosed @ e.session.shown;
    Fun.protect
      ~finally:(fun () -> conceal e)
      (fun () -> Termination.check e group);
    (* Agda's [checkProjectionLikeness_] examines only a completed
       singleton group. The kernel can then inspect its checked clauses. *)
    match group with
    | [ (id, _) ]
      when Options.projection_like e.options
           && not
                (Ids.mem e.session.seals id
                || Ids.mem e.session.irrelevant id
                || Ids.mem e.session.not_projection_like id) ->
        (Core.global e.core id).projection_status <- Core.Projection_candidate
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
    finish_declaration e mark)

(* The clauses of a sealed definition are checked where its own kind of
   sealed definitions unfold, and what they declare is sealed alike. *)
let checking_body e id check =
  (* A definition in a sealed block is sealed even when its signature is
     declared outside the block. *)
  if e.sealing <> Transparent && not (Ids.mem e.session.seals id) then seal e id;
  match Ids.find_opt e.session.seals id with
  | None -> check ()
  | Some seal ->
      let unfolding, sealing =
        match seal.owner with
        | Non_terminating -> (concrete, Transparent)
        | Abstract_in _ -> ({ concrete with abstract = true }, Sealing_abstract)
        | Opaque_in block -> ({ concrete with block }, Sealing_opaque block)
      in
      let outer = e.sealing in
      e.sealing <- sealing;
      Fun.protect
        ~finally:(fun () -> e.sealing <- outer)
        (fun () -> with_unfolding e unfolding check)

(* Abstract and opaque definitions never learn their types from their
   clauses. *)
let missing_sealed_signature e token name =
  fail e token
    (Printf.sprintf "Missing type signature for %s definition %s."
       (match e.sealing with
       | Sealing_opaque _ -> "opaque"
       | Transparent | Sealing_abstract -> "abstract")
       name)

let[@zero_alloc strict] declaration_deferral e ~defer_metas =
  if defer_metas || e.defer_local_types then Some true else None

type overlap = More_patterns | Specialized | Disjoint

let rec compare_patterns core earlier later =
  match (earlier, later) with
  | P_as (_, _, earlier), _ -> compare_patterns core earlier later
  | _, P_as (_, _, later) -> compare_patterns core earlier later
  | P_con (left, left_fields, _), P_con (right, right_fields, _) ->
      if List.exists (fun id -> List.mem id right) left then
        compare_arguments core left_fields right_fields
      else Disjoint
  | P_literal (left, _), P_literal (right, _) ->
      if Core.equal_literals left right then More_patterns else Disjoint
  | (P_con _ | P_literal _), (P_var _ | P_wild | P_dot _) -> Specialized
  | P_absurd _, _ | _, P_absurd _ -> Disjoint
  | _ -> More_patterns

and compare_arguments core (earlier : arg_pattern list)
    (later : arg_pattern list) =
  Core.tick core;
  match (earlier, later) with
  | first :: earlier, second :: later
    when first.visibility = second.visibility
         && first.argument = second.argument -> (
      match compare_patterns core first.pattern second.pattern with
      | More_patterns -> compare_arguments core earlier later
      | (Specialized | Disjoint) as result -> result)
  | _ -> More_patterns

let rec copy_clause (node : node) =
  let catchall =
    match node.catchall with Needed token -> Marked token | other -> other
  in
  {
    node with
    catchall;
    used = false;
    children = List.map copy_clause node.children;
  }

(* A single inexact leaf justifies the pragma on the whole source clause. *)
let rec check_catchalls e id nodes =
  List.iter
    (fun node ->
      (match node.catchall with
      | Marked token ->
          warn e token UselessPragma
            ("Superfluous CATCHALL pragma\nwhen checking the definition of "
            ^ Core.short_name (Core.global e.core id).name)
      | Unmarked | Needed _ -> ());
      if node.children <> [] then check_catchalls e id node.children)
    nodes

let rec wrap count tree =
  if count = 0 then tree else wrap (count - 1) (Bind tree)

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
          | Var index when index >= depth ->
              let slot = index - depth in
              if slot >= arity || Bytes.get seen slot <> '\000' then false
              else (
                Bytes.set seen slot '\001';
                true)
          | Lam (_, body) -> linear (depth + 1) body
          | Pi (binder, domain, body) ->
              binder.tactic = None && linear depth domain
              && linear (depth + 1) body
          | App (fn, argument) -> linear depth fn && linear depth argument
          | Proj (record, _, _) -> linear depth record
          | Sort (Universe level | Proposition level | Strict level) ->
              linear depth level
          (* A recursive cycle must not unfold while its termination
             check is still pending. Only follow older definitions. *)
          | Def id -> id < owner
          | Meta _ -> false
          | Var _ | Con _ | Lit _ | Sort _ -> true
        in
        Core.restore_depth core saved;
        accepted
      in
      linear 0 body && Bytes.contains seen '\000'

let install_function e id parameters tree =
  let tree = wrap parameters tree in
  install e id tree;
  if
    Options.auto_inline e.options
    && (not e.shadowing) && auto_inline e.core id tree
  then Ids.replace e.session.inline id ()

let compile_with_mode ?postpone e mode problem =
  let outer = e.clause_mode in
  e.clause_mode <- mode;
  Fun.protect
    (fun () -> Clauses.compile ?postpone e problem)
    ~finally:(fun () -> e.clause_mode <- outer)

(* A clause excluded by coverage still has to type check under its own
   patterns. Check it independently and keep the original decision tree. *)
let check_unreachable_clauses ~postpone e (p : problem) =
  let checked =
    List.filter_map
      (fun (row : row) ->
        let node = row.rhs.node in
        if
          node.used || node.body = None || node.children <> []
          || node.where_ <> None || node.withs <> [] || node.rewrites <> []
          || node.using_ <> []
        then None
        else
          let isolated = copy_clause node in
          let isolated_row =
            { row with rhs = { row.rhs with node = isolated } }
          in
          ignore
            (compile_with_mode ~postpone e (Partial p.owner)
               { p with rows = [ isolated_row ] });
          if isolated.used then
            let token =
              match row.rest with
              | pattern :: _ when node.token = p.owner_token -> pattern.origin
              | _ -> node.token
            in
            Some (node, token)
          else None)
      p.rows
  in
  List.iter
    (fun (node, token) ->
      warn e token UnreachableClauses "Unreachable clause";
      node.used <- true)
    checked

(* A later rewrite can capture a variable that the decision tree already
   specialized for an earlier clause. Check the source clause in the
   context of its own patterns and invoke it from the selected branches. *)
let clause_helpers e (p : problem) (global : Core.global) =
  let rec rewrites (node : node) =
    node.rewrites <> [] || List.exists rewrites node.children
  in
  let rec scan prior helpers = function
    | [] -> helpers
    | row :: rest -> (
        let node = row.rhs.node in
        match node.where_ with
        | Some (Parse.Named_where _) -> helpers
        | _ ->
            let helpers =
              if
                rewrites node
                && List.exists
                     (fun earlier ->
                       compare_arguments e.core earlier node.patterns
                       = Specialized)
                     prior
              then (
                let cloned = copy_clause node in
                let row = { row with rhs = { row.rhs with node = cloned } } in
                e.auxiliaries <- e.auxiliaries + 1;
                let name =
                  Printf.sprintf "%s-clause-%d"
                    (Core.short_name global.name)
                    e.auxiliaries
                in
                let helper =
                  Core.add_global e.core ~name:(qualified e name)
                    ~type_:global.type_ ~type_value:global.type_value
                    (Function { tree = None; constant = None; builtin = None })
                in
                let tree =
                  compile_with_mode e (Partial helper)
                    {
                      p with
                      rows = [ row ];
                      owner = helper;
                      owner_token = node.token;
                    }
                in
                (match unused_node [ cloned ] with
                | Some node ->
                    fail e node.token
                      "this clause is unreachable and was not checked"
                | None -> ());
                install e helper (wrap p.ctx.level tree);
                e.group <- (helper, node.token) :: e.group;
                (node.token, helper) :: helpers)
              else helpers
            in
            scan (node.patterns :: prior) helpers rest)
  in
  match p.rows with
  | [] | [ _ ] -> []
  | rows ->
      if List.exists (fun row -> rewrites row.rhs.node) rows then
        scan [] [] rows
      else []

(* The open metavariables of the signature of [id]. *)
let signature_open_count e id =
  List.fold_left
    (fun count (other, first, limit) ->
      if other <> id then count
      else
        let count = ref count in
        for meta = first to limit - 1 do
          if not (Core.meta_solved e.core meta || Core.meta_frozen e.core meta)
          then incr count
        done;
        !count)
    0 e.deferred

(* As upstream's mutual block, whose metavariables are frozen when it ends:
   a function other than [waiting] is declared without its clauses yet. *)
let mutual_block_open e waiting =
  List.exists (fun (other, _) -> not (List.mem other waiting)) e.pending

(* The remaining clauses of a mutual block can still determine an earlier
   function's signature. Hand its open ranges to the next pending function
   so the last definition checks them before the group is closed. The
   current clause bodies are still due at their ordinary boundary. *)
let signature_ranges e id =
  let own, others =
    List.partition (fun (other, _, _) -> other = id) e.deferred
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
              match (Core.global e.core other).definition with
              | Function _ -> Some other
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
    scope_names = e.scope;
    scope_fixities = e.fixities;
    scope_instances = e.scoped_instances;
  }

(* Run [run] in the scope [written], where the clauses of a postponed
   definition were written, and return to the current scope afterwards. *)
let in_scope e (written : written_scope) run =
  let current = current_scope e in
  e.scope <- written.scope_names;
  e.fixities <- written.scope_fixities;
  e.scoped_instances <- written.scope_instances;
  Fun.protect run ~finally:(fun () ->
      e.scope <- current.scope_names;
      e.fixities <- current.scope_fixities;
      e.scoped_instances <- current.scope_instances)

let pending_path_domain e ctx domain body =
  Options.cubical e.options = `Full
  && Option.is_some
       (path_type e (Core.instantiate e.core body (VRigid (ctx.level, []))))
  && term_has_meta e (quote e ctx domain)

(* A local [(x , (y , z))] can expose the outer record before its
   field family is known. As for a pattern lambda, let the enclosing
   use determine that family before attempting the nested split. *)
let pending_record_split e ctx domain (nodes : node list) =
  match nodes with
  | {
      patterns =
        { visibility = Explicit; pattern = P_con (_, fields, _); _ } :: _;
      _;
    }
    :: _
    when List.exists
           (fun (field : arg_pattern) ->
             Core.tick e.core;
             match field.pattern with P_con _ -> true | _ -> false)
           fields -> (
      match Core.force e.core domain with
      | VDef (data, _ :: _) as record -> (
          match datatype_of e data with
          | Some { record = true; defined = true; _ } ->
              term_has_meta e (quote e ctx record)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* [written_in]: a postponed definition is checked again in the scope its
   clauses are written in. *)
let rec define_function ?(trailing = As_written) ?written_in ?field_modules
    ?(defer_metas = false) ?(boundaries = []) e ctx id token nodes =
  let written = Option.value written_in ~default:(current_scope e) in
  let postpone =
    e.nesting = 0
    && signature_open_count e id > 0
    &&
    match e.postponed_definitions with
    | None -> false
    | Some waiting ->
        mutual_block_open e
          (id :: List.map (fun waiting -> waiting.definition) waiting)
  in
  let mark = Core.meta_count e.core in
  let global = Core.global e.core id in
  let target = ref global.type_value in
  for slot = 0 to ctx.level - 1 do
    target := instantiate_pi e !target (slot_value ctx slot)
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
           node.patterns <> []
           || node.withs <> []
              && Options.cubical e.options = `Full
              && Options.two_level e.options
       | [] -> false)
    &&
    match Core.force e.core !target with
    | VFlex _ -> true
    | VDef _ as path when Options.cubical e.options = `Full -> (
        (* Untyped lambda endpoints leave the carrier open. A later use
           can decide whether the next pattern binds an ordinary argument
           or another interval. Retry the whole clause with its boundaries. *)
        match (nodes, path_type e path) with
        | { patterns = first :: second :: _; _ } :: _, Some (_, family, _, _)
          when first.visibility = Explicit && second.visibility = Explicit -> (
            Core.tick e.core;
            let result = Core.apply e.core family (VRigid (ctx.level, [])) in
            match Core.force e.core result with VFlex _ -> true | _ -> false)
        | _ -> false)
    | VPi ({ visibility = Explicit; _ }, domain, body)
      when (match nodes with
           | { patterns = _ :: _ :: _; _ } :: _ -> true
           | {
               patterns = [ { visibility = Explicit; pattern = P_con _; _ } ];
               where_ = Some (Parse.Local_where _);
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
    | VPi ({ visibility = Explicit; _ }, domain, _)
      when pending_record_split e ctx domain nodes ->
        true
    | VPi ({ visibility = Explicit; _ }, domain, _)
      when Options.cubical e.options = `Full -> (
        match nodes with
        | { patterns = { pattern = P_con _; _ } :: _; _ } :: _ -> (
            match Core.force e.core domain with
            | VFlex _ -> true
            | _ ->
                (* A fibrant split also needs the sort of its motive.
                   The enclosing expression can supply the missing result
                   before the ordinary split and coverage checks run. *)
                let rec pending_result level type_ =
                  match Core.force e.core type_ with
                  | VFlex _ -> true
                  | VPi (_, _, body) ->
                      Core.tick e.core;
                      pending_result (level + 1)
                        (Core.instantiate e.core body (VRigid (level, [])))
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
          rhs = { node; rewrites = node.rewrites; inline_names = [] };
          active = [];
          bindings = [];
          dots = [];
          inexact = false;
          erased_pattern = false;
          rest = node.patterns;
          trailing;
        })
      nodes
  in
  e.nesting <- e.nesting + 1;
  let outer_modules = e.clause_modules in
  e.clause_modules <-
    (match field_modules with None -> [] | Some modules -> !modules);
  let p =
    {
      ctx;
      flexible = ctx.level;
      target = !target;
      rows;
      exposed = [];
      inherited = [];
      owner = id;
      owner_token = token;
      boundaries;
    }
  in
  let compile_here () =
    if pending_telescope then
      raise (Clauses.Stuck_split (token, "undetermined function type"));
    Clauses.check_absurd_clauses e p;
    let tree =
      match clause_helpers e p global with
      | [] -> Clauses.compile ~postpone e p
      | helpers ->
          compile_with_mode ~postpone e (Uses_clause_functions (id, helpers)) p
    in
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
    and sizes = !(e.size_constraints) in
    match Core.undo_on_error e.core compile with
    | tree -> finish tree
    | exception Clauses.Stuck_split (stuck_token, message) ->
        e.obligations <- obligations;
        e.instance_obligations <- instances;
        e.constructor_obligations <- constructors;
        e.size_constraints := sizes;
        e.clause_modules <- outer_modules;
        e.nesting <- e.nesting - 1;
        e.postponed_definitions <-
          Some
            ({
               definition = id;
               definition_ctx = ctx;
               written_in = written;
               definition_token = token;
               clauses = List.map copy_clause nodes;
               trailing;
               open_before = signature_open_count e id;
               stuck = (stuck_token, message);
             }
            :: Option.value e.postponed_definitions ~default:[])

and finish_function ~field_modules ~defer_metas e ctx id token nodes mark
    outer_modules tree =
  let clause_modules = e.clause_modules in
  e.clause_modules <- outer_modules;
  e.nesting <- e.nesting - 1;
  (match unused_node nodes with
  | Some node ->
      fail e node.token "this clause is unreachable and was not checked"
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
           && not (Ids.mem e.session.seals id) ->
        let rec higher = function
          | Bind rest | Bound (_, rest) -> higher rest
          | Split { data; branches; _ } ->
              (* The coordinate may live in a record field. Its first
                 face can wait for a split on the next field. *)
              Ids.mem e.session.higher_inductive data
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
        let mixed (node : node) =
          match node.body with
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
  finish_declaration ?wait_for ?defer e mark ~also;
  install_function e id ctx.level tree;
  (match tree with Body _ -> capture_let_value e id | _ -> ());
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
          if not (Core.convertible e.core eq.level eq.left eq.right) then
            fail e eq.origin "unsolved constraint";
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
  match e.postponed_definitions with
  | None | Some [] -> ()
  | Some waiting -> (
      let final =
        final
        || (not e.defer_local_types)
           && not
                (mutual_block_open e
                   (List.map (fun waiting -> waiting.definition) waiting))
      in
      let ready =
        List.filter
          (fun waiting ->
            final
            || signature_open_count e waiting.definition < waiting.open_before)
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
                define_function ~trailing:waiting.trailing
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
      | Parse.Named _ -> fail e inner.first "not a valid let binding"
      | _ -> (
          match pattern_of e ctx inner with
          | P_var (_, token) -> ([ token ], None)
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
             fail e (Operators.tree_token e tree) "not a valid let binding")
       arguments)

(* Agda's [checkMacroType]: the last argument of a macro is the hole, of
   type [Term], and its result is [TC ⊤]. *)
let check_macro_type e token id =
  let term_type = Quotation.tactic_type e token in
  let rec last level type_ =
    match Core.force e.core type_ with
    | VPi (binder, domain, closure) -> (
        let codomain = Core.instantiate e.core closure (VRigid (level, [])) in
        match Core.force e.core codomain with
        | VPi _ -> last (level + 1) codomain
        | _ -> (level, VPi (binder, domain, closure)))
    | other -> (level, other)
  in
  let level, result = last 0 (Core.global e.core id).type_value in
  let expected = Core.eval e.core [] term_type in
  match Core.equate e.core level result expected with
  | () -> ()
  | exception Mismatch ->
      fail e token "Result type of a macro must be Term → TC ⊤"

let register_macro e token id =
  match e.macro_block with
  | Some nesting when nesting = e.nesting ->
      check_macro_type e token id;
      Ids.replace e.session.macros id ()
  | _ -> ()

(* Register each let variable before a sibling can quote it. Only a
   simple body is transparent to termination, as in Agda's substitution
   of let values. A function matching a record stays a call. *)
let register_let e id =
  let kind =
    match (Core.global e.core id).definition with
    | Function { tree = Some tree; _ } when Termination.inlinable tree ->
        Ids.replace e.session.inline id ();
        Inline_let
    | _ -> Pattern_let
  in
  Ids.replace e.session.let_values id kind

let infer_definition ?(arguments = []) e ctx name token (clause : Parse.clause)
    =
  match clause.rhs with
  | Some rhs ->
      let mark = Core.meta_count e.core in
      let infer ctx =
        (* The inferred owner has no signature in scope while its where
           declarations are checked. Check its name in their scope too. *)
        if Option.is_some clause.where_ && name <> "_" then
          fresh e token name Definition;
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
            let expected = eval e ctx (fresh_meta e ctx) in
            (Expression.check e ctx rhs expected, expected)
        | [] -> Expression.infer e ctx rhs
        | arguments ->
            Expression.infer_lambda e ctx token
              (lambda_binders e ctx arguments)
              rhs
      in
      let term, type_ =
        match clause.where_ with
        | Some _ when e.shadowing -> fail e token "not a valid let binding"
        | Some (Parse.Local_where declarations) ->
            e.hooks.local_block e ctx declarations infer
        | Some (Parse.Named_where module_) ->
            e.hooks.named_where e ~public:(not e.private_) ~defer_export:false
              ~outer:ctx.level ctx module_ infer
        | None -> infer ctx
      in
      finish_declaration
        ?defer:(declaration_deferral e ~defer_metas:false)
        e mark;
      let id = add_function e ctx name (quote e ctx type_) in
      register_macro e token id;
      if e.compile_time > 0 then Ids.replace e.session.erased id ();
      install_function e id ctx.level (Body term);
      capture_let_value e id;
      if e.shadowing && name <> "_" then register_let e id;
      if name <> "_" then declare e name (global_entity id ctx.level 0);
      e.group <- (id, token) :: e.group;
      end_group e;
      id
  | None -> fail e token ("missing type signature for " ^ name)

(* [let (a , b) = e]: the value is taken apart by the constructor of a
   record with eta-equality, which cannot fail to match; the names are
   definitions that project it. *)
let pattern_binding e (ctx : ctx) token (clause : Parse.clause) =
  let mark = Core.meta_count e.core in
  let term, type_ = Expression.infer e ctx (Option.get clause.rhs) in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  (* The body can determine arguments of a record used in a local pattern. *)
  finish_declaration ?defer:(declaration_deferral e ~defer_metas:false) e mark;
  e.auxiliaries <- e.auxiliaries + 1;
  let value =
    add_function e ctx
      (Printf.sprintf "let-%d" e.auxiliaries)
      (quote e ctx type_)
  in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Bind tree)
  in
  install e value (bound ctx.level (Body term));
  capture_let_value e value;
  let before = e.defined in
  Binders.bind_pattern e ctx
    (Operators.tree_of ~sections:false ~constructors:true e ctx clause.lhs)
    (fst (Heads.global_reference e ctx value ctx.level))
    type_;
  let rec register = function
    | names when names == before -> ()
    | name :: rest ->
        (match Scope.find e.scope name with
        | Some { entity = Global { id; _ }; _ } -> register_let e id
        | _ -> raise (Internal "let pattern variable"));
        register rest
    | [] -> raise (Internal "let pattern scope")
  in
  register e.defined;
  ignore token

(* Define a function from its clauses. Clauses that project the result
   define it field by field, each field as a function of its own. *)
let rec define_group ?(allow_named = true) ?(defer_metas = false)
    ?(path_field = false) ?field_modules e ctx id name head mine =
  let projected = List.exists Copatterns.projected mine in
  if
    (not projected)
    || List.exists (function _, _, Lhs_name _ -> true | _ -> false) mine
  then
    let mine =
      if projected then Copatterns.mixed_branches e ctx mine else mine
    in
    define_function ?field_modules ~defer_metas
      ~trailing:(if e.shadowing then Let_binding else As_written)
      e ctx id head
      (build_nodes ~allow_named e ctx name mine None)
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
              build_nodes ~allow_named e ctx part.name part.clauses None
            in
            let faces =
              Copatterns.clause_boundaries e ~outer:ctx.level face part nodes
            in
            define_function ?field_modules ~defer_metas:defer ~boundaries:faces
              ~trailing:(if e.shadowing then Let_binding else As_written)
              e ctx part.auxiliary part.token nodes;
            if faces <> [] then by_clause := part.auxiliary :: !by_clause
        | _ ->
            define_group ?field_modules ~allow_named ~defer_metas:defer
              ~path_field:(path_field || boundaries <> [])
              e ctx part.auxiliary part.name part.token part.clauses);
    Copatterns.refute_missing e head missing;
    List.iter
      (fun (face : Record_boundary.t) ->
        let face = { face with by_clause = !by_clause } in
        if Ids.mem e.session.coinductive face.record then
          e.coinductive_faces <- (head, face) :: e.coinductive_faces
        else Copatterns.check_boundary e head face)
      boundaries;
    let own, others =
      List.partition (fun (other, _, _) -> other = id) e.deferred
    in
    e.deferred <- others;
    finish_declaration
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

let let_pattern e ctx name (clause : Parse.clause) =
  e.shadowing && clause.withs = [] && clause.rewrites = [] && clause.using_ = []
  && clause.with_patterns = [] && clause.where_ = None && clause.rhs <> None
  &&
  match Scope.find e.scope name with
  | Some { entity = Constructors _; _ } -> lookup ctx name < 0
  | _ -> false

(* Scope declarations are prepended to [defined]. Hide only the new names
   that shadow context variables, and preserve their slots for references. *)
let after_let_group e ctx before =
  if not e.shadowing then ctx
  else
    let rec shadows hidden = function
      | names when names == before -> hide hidden ctx
      | name :: names ->
          let hidden = if lookup ctx name < 0 then hidden else name :: hidden in
          shadows hidden names
      | [] -> raise (Internal "let declaration scope")
    in
    shadows [] e.defined

(* As in Agda's [LetDef], a function bound by a let has one clause, without
   [with], [rewrite], or [where], and with a right-hand side. Its patterns
   become lambda binders: absurd, dot, and literal patterns are not valid
   let bindings, and a constructor pattern must be a record pattern
   (ShouldBeRecordPattern). *)
let let_function e ctx head (clauses : (int * Parse.clause * lhs) list) =
  let record_constructor id =
    match (Core.global e.core id).definition with
    | Constructor { datatype; _ } -> (
        match datatype_of e datatype with
        | Some info -> info.record
        | None -> false)
    | _ -> false
  in
  let rec binder = function
    | P_var _ | P_wild -> ()
    | P_as (_, _, inner) -> binder inner
    | P_con (ids, arguments, token) ->
        if not (List.for_all record_constructor ids) then
          fail e token
            "a let-bound function can match only on a record constructor";
        List.iter
          (fun (argument : arg_pattern) -> binder argument.pattern)
          arguments
    | P_literal (_, token) | P_absurd token ->
        fail e token "not a valid let binding"
    | P_dot (expr : Parse.expr) -> fail e expr.first "not a valid let binding"
  in
  match clauses with
  | [ (_, clause, Lhs_name (_, _, arguments)) ]
    when clause.withs = [] && clause.rewrites = [] && clause.using_ = []
         && clause.with_patterns = [] && clause.where_ = None
         && clause.rhs <> None ->
      List.iter
        (fun tree ->
          match (argument_pattern e ctx tree).pattern with
          | P_as (_, token, _) ->
              (* Agda names the binder after the as-pattern and binds the
                 pattern inside it again, and the two disagree. *)
              fail e token
                "an as-pattern cannot name an argument of a let-bound function"
          | pattern -> binder pattern)
        arguments
  | _ -> fail e head "not a valid let binding"

let rec define_clauses e ctx clauses (on_anonymous @ local) =
  match clauses with
  | [] -> ()
  | (token, (clause : Parse.clause), first) :: following -> (
      let before = e.defined in
      match lhs_root first with
      | None -> fail e token "an ellipsis needs a preceding with clause"
      | Some (name, head) when let_pattern e ctx name clause ->
          (* Consecutive bindings can destructure with the same constructor. *)
          pattern_binding e ctx head clause;
          if following <> [] then
            define_clauses e
              (after_let_group e ctx before)
              following on_anonymous
      | Some (name, head) ->
          let plain_underscore =
            match first with Lhs_name ("_", _, []) -> true | _ -> false
          in
          let rec own taken = function
            | ((_, (clause : Parse.clause), lhs) as entry) :: rest
              when match lhs_root lhs with
                   | None -> true
                   | Some (other, _) ->
                       String.equal other name
                       && ((not plain_underscore) || taken = []
                         || clause.with_patterns <> []) ->
                own (entry :: taken) rest
            | rest -> (List.rev taken, rest)
          in
          let mine, rest = own [] clauses in
          (match function_of e name with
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
              let outer = e.irrelevant_body in
              let irrelevant = Ids.mem e.session.irrelevant id in
              if irrelevant then e.irrelevant_body <- true;
              (* Agda checks a dotted let's value under the binding's
                 modality. Only variables already in scope become relevant.
                 The value's own binders keep their declared relevance. *)
              let body_ctx =
                if e.shadowing && irrelevant then
                  let binders =
                    List.map
                      (fun (b : binder) ->
                        if b.irrelevant then { b with irrelevant = false }
                        else b)
                      ctx.binders
                  in
                  { ctx with binders }
                else ctx
              in
              (* The clauses of an erased definition are checked in
                 compile-time mode. *)
              Fun.protect
                ~finally:(fun () -> e.irrelevant_body <- outer)
                (fun () ->
                  erased_position e (Ids.mem e.session.erased id) (fun () ->
                      checking_body e id (fun () ->
                          define_group e body_ctx id name head mine)));
              (if e.shadowing then
                 match Scope.find own name with
                 | Some entry ->
                     register_let e id;
                     e.scope <- Scope.add e.scope name entry
                 | None -> ());
              if name = "_" then on_anonymous head id
          | None -> (
              if Spellings.mem name e.declared then
                fail e head ("duplicate definition of " ^ name)
              else if
                (match first with Lhs_name (_, _, []) -> true | _ -> false)
                && List.length mine = 1
                && clause.withs = [] && clause.rewrites = []
                && clause.using_ = [] && clause.with_patterns = []
              then (
                if e.sealing <> Transparent && not e.shadowing then
                  missing_sealed_signature e head name;
                if name <> "_" then fresh e head name Definition;
                let id = infer_definition e ctx name head clause in
                if name = "_" then on_anonymous head id)
              else
                match first with
                | Lhs_name (_, _, (_ :: _ as arguments))
                  when e.shadowing && name <> "_" && List.length mine = 1 ->
                    let_function e ctx head mine;
                    fresh e head name Definition;
                    ignore
                      (infer_definition ~arguments e ctx name head clause : int)
                | _ -> fail e head ("missing type signature for " ^ name)));
          if rest <> [] then
            define_clauses e (after_let_group e ctx before) rest on_anonymous)

(* A dotted signature declares an irrelevant definition: its clauses are
   checked as irrelevant, and it can only be used in irrelevant positions. *)
(* A [@(tactic t)] attribute belongs to a field or a function type's binder;
   agx refuses it on any other declaration. *)
let refuse_tactic e = function
  | None -> ()
  | Some (tactic : Parse.expr) ->
      unsupported e tactic.first "a tactic attribute outside a record's fields"

let declare_signature ?(irrelevant = false) ?(erased = false)
    ?(declared = ignore) e ctx ~postulate name (type_ : Parse.expr) =
  let mark = Core.meta_count e.core in
  (* Like upstream, what a type signature declares, such as a
     pattern-matching lambda, does not belong to an opaque block. *)
  let sealing = e.sealing in
  (match sealing with Sealing_opaque _ -> e.sealing <- Transparent | _ -> ());
  let check_size_postulate = postulate && ctx.level > 0 && Sizes.active e in
  let fresh_sizes = !(e.size_constraints) = [] in
  let term, sort, _ =
    Fun.protect
      ~finally:(fun () -> e.sealing <- sealing)
      (fun () -> signature ~sorts:check_size_postulate e ctx type_)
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
  finish_declaration
    ~defer:((not postulate) || (e.defer_local_types && not check_size_postulate))
    e mark;
  if check_size_postulate && sort = VSize_universe then
    fail e name "cannot postulate a size in a parameterized module";
  let limit = Core.meta_count e.core in
  let anonymous = (Lex.token e.tokens name).#kind = Lex.Underscore in
  let spelling = if anonymous then "_" else text e name in
  if not anonymous then fresh e name spelling Definition;
  if e.sealing <> Transparent && (not postulate) && limit > mark then
    for meta = mark to limit - 1 do
      if not (Core.meta_solved e.core meta || Core.meta_frozen e.core meta) then
        missing_sealed_signature e name spelling
    done;
  let id = add_function e ctx spelling term in
  if irrelevant then Ids.replace e.session.irrelevant id ();
  (* In compile-time mode every new definition is erased, as in Agda's hard
     compile-time mode. *)
  if erased || e.compile_time > 0 then Ids.replace e.session.erased id ();
  if postulate then (
    Ids.remove e.session.seals id;
    (Core.global e.core id).definition <- Axiom;
    Option.iter
      (Positivity.declare_polarities e name id ~prefix:ctx.level)
      (Names.find_opt spelling e.polarity_pragmas))
  else (
    e.pending <- (id, name) :: e.pending;
    if limit > mark then e.deferred <- (id, mark, limit) :: e.deferred);
  (* [_ : T] followed by [_ = e] checks a term without naming it. *)
  if not anonymous then declare e spelling (global_entity id ctx.level 0);
  declared id

let declare_variable e (ctx : ctx) ~visibility ~irrelevant ~erased name
    (type_ : Parse.expr) =
  let session = e.session in
  if session.generalizable_count = Array.length session.generalizables then (
    let capacity = max 16 (2 * session.generalizable_count) in
    let grown =
      Array.make capacity
        {
          variable = "";
          variable_tokens = e.tokens;
          variable_path = e.path;
          variable_scope = Scope.empty ();
          variable_level = 0;
          variable_names = [];
          variable_telescope = [];
          variable_type = type_;
          variable_binder = Core.explicit "";
        }
    in
    Array.blit session.generalizables 0 grown 0 session.generalizable_count;
    session.generalizables <- grown);
  let index = session.generalizable_count in
  session.generalizables.(index) <-
    {
      variable = text e name;
      variable_tokens = e.tokens;
      variable_path = e.path;
      variable_scope = e.scope;
      variable_level = ctx.level;
      variable_names = ctx.names;
      variable_telescope = ctx.telescope;
      variable_type = type_;
      variable_binder =
        { (Core.explicit (text e name)) with visibility; irrelevant; erased };
    };
  session.generalizable_count <- index + 1;
  fresh e name (text e name) Definition;
  declare e (text e name) (Generalizable index)
