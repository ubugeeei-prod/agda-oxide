include Definition_clauses
module Completion = Definition_completion
module Postponement = Definition_postponement

let signature_open_count, signature_ranges, mutual_block_open =
  Definition_ranges.(signature_open_count, signature_ranges, mutual_block_open)

let pending_path_domain = Postponement.pending_path_domain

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

type modules = (int * string option * Session.entity Scope.t * bool) list

(* A definition whose clauses are being checked. *)
type checked = {
  id : int;
  token : int;
  ctx : Session.ctx;
  nodes : Session.node list;
  (* The metavariables before its clauses. *)
  mark : int;
  (* The where modules of the enclosing clause. *)
  outer_modules : modules;
  (* Collects the where modules of a field's clauses, instead of publishing
     them. *)
  field_modules : modules ref option;
  defer_metas : bool;
}

let publish_modules e checked modules =
  match checked.field_modules with
  | Some published -> published := modules
  | None ->
      List.iter
        (fun (token, name, contents, public) ->
          Imports.install_where e token name contents ~public)
        (List.rev modules)

let finish_function (e : Session.state) checked tree =
  let { id; token; ctx; nodes; mark; _ } = checked in
  let clause_modules = e.clause_modules in
  e.clause_modules <- checked.outer_modules;
  e.nesting <- e.nesting - 1;
  (match Patterns.unused_node nodes with
  | Some node ->
      Session.fail e node.Session.token
        "this clause is unreachable and was not checked"
  | None -> ());
  check_catchalls e id nodes;
  (* The enclosing definition's mark also covers its where declarations. *)
  let also = signature_ranges e id in
  let defer = declaration_deferral e ~defer_metas:checked.defer_metas in
  let waits =
    defer = None && Completion.waits_for_termination e id nodes tree
  in
  if defer = None && Completion.defers_metas e ctx id token mark tree then (
    Metas.finish_declaration ~defer:true e mark;
    e.deferred <-
      (id, mark, Term.meta_count e.core)
      :: List.fold_left
           (fun acc (first, limit) -> (id, first, limit) :: acc)
           e.deferred also)
  else
    Metas.finish_declaration
      ?wait_for:(if waits then Some id else None)
      ?defer ~owner:id e mark ~also;
  install_function e id ctx.Context.level tree;
  (match tree with Term.Body _ -> Session.capture_let_value e id | _ -> ());
  publish_modules e checked clause_modules;
  e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
  e.group <- (id, token) :: e.group;
  end_group e;
  if waits then Completion.discharge e

(* An unannotated name for one identifier takes its type, when the signature
   was left to this clause. *)
let infer_alias (e : Session.state) ctx id target nodes =
  let is_deferred meta =
    List.exists
      (fun (owner, start, limit) -> owner = id && start <= meta && meta < limit)
      e.deferred
  in
  match ((Term.global e.core id).Term.type_, nodes) with
  | ( Term.Meta meta,
      [
        ({ Session.body = Some ({ Parse.form = Parse.Ident; _ } as rhs); _ } as
         node);
      ] )
    when ctx.Context.level = 0 && (not e.shadowing)
         && (not (Term.meta_solved e.core meta))
         && is_deferred meta && node.patterns = [] && node.withs = []
         && node.rewrites = [] && node.using_ = [] && node.where_ = None ->
      Expression.infer_alias_type e ctx rhs target
  | _ -> ()

let initial_row ~trailing node =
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
  }

(* Check the clauses and compile them to a tree. *)
let compile_clauses e (problem : Session.problem) nodes ~postpone
    ~waits_for_telescope =
  if
    waits_for_telescope
    || postpone && e.Session.defer_local_types && (not e.shadowing)
       && e.compile_time = 0 && (not e.irrelevant_body)
       && Definition_ranges.nested_split e problem.owner nodes
  then
    raise
      (Clauses.Stuck_split (problem.owner_token, "undetermined function type"));
  Clauses.check_absurd_clauses ~postpone e problem;
  let tree =
    compile_clause_bodies ~postpone ~parameters:problem.ctx.level e problem
  in
  check_unreachable_clauses ~postpone e problem;
  tree

(* Leave a definition whose split is stuck until its block is retried. *)
let postpone_definition (e : Session.state) checked ~trailing ~written stuck =
  e.clause_modules <- checked.outer_modules;
  e.nesting <- e.nesting - 1;
  let waiting =
    {
      Session.definition = checked.id;
      Session.definition_ctx = checked.ctx;
      Session.written_in = written;
      Session.definition_token = checked.token;
      Session.clauses = List.map copy_clause checked.nodes;
      Session.trailing;
      Session.open_before = signature_open_count e checked.id;
      Session.stuck;
    }
  in
  e.postponed_definitions <-
    Some (waiting :: Option.value e.postponed_definitions ~default:[])

(* [written_in]: a postponed definition is checked again in the scope its
   clauses are written in. *)
let define_function ?(trailing = Session.As_written) ?written_in ?field_modules
    ?(defer_metas = false) ?(boundaries = []) (e : Session.state) ctx id token
    nodes =
  let written = Option.value written_in ~default:(current_scope e) in
  let publishes_module = Option.is_some field_modules in
  let may_postpone =
    Postponement.may_postpone e id
      ~is_retry:(Option.is_some written_in)
      ~publishes_module
  in
  let mark = Term.meta_count e.core in
  let target =
    Session.instantiate_prefix e ctx ctx.Context.level
      (Term.global e.core id).Term.type_value
  in
  infer_alias e ctx id target nodes;
  let waits_for_telescope =
    Postponement.waits_for_telescope e ctx id target nodes ~publishes_module
  in
  (* A postponed helper could publish its module outside its field
     group. Keep helpers with named clauses in the group's scope.
     A projected with-clause must also discharge its endpoints before
     returning to the field planner. *)
  let postpone =
    boundaries = []
    && (may_postpone || waits_for_telescope)
    && not publishes_module
  in
  e.nesting <- e.nesting + 1;
  let outer_modules = e.clause_modules in
  e.clause_modules <-
    (match field_modules with None -> [] | Some modules -> !modules);
  let checked =
    { id; token; ctx; nodes; mark; outer_modules; field_modules; defer_metas }
  in
  let problem =
    {
      Session.ctx;
      Session.flexible = ctx.level;
      Session.target;
      Session.rows = List.map (initial_row ~trailing) nodes;
      Session.exposed = [];
      Session.inherited = [];
      Session.owner = id;
      Session.owner_token = token;
      Session.boundaries;
    }
  in
  let compile () =
    let compile_here () =
      compile_clauses e problem nodes ~postpone ~waits_for_telescope
    in
    match written_in with
    | None -> compile_here ()
    | Some written -> in_scope e written compile_here
  in
  if not postpone then finish_function e checked (compile ())
  else
    let restore = Postponement.save_obligations e in
    let outer_body = e.awaiting_body in
    e.awaiting_body <- e.nesting;
    let postpone stuck =
      restore ();
      postpone_definition e checked ~trailing ~written stuck
    in
    match
      Fun.protect
        ~finally:(fun () -> e.awaiting_body <- outer_body)
        (fun () -> Unify.undo_on_error e.core compile)
    with
    | tree -> finish_function e checked tree
    | exception Clauses.Stuck_split (stuck_token, message) ->
        postpone (stuck_token, message)
    | exception Session.Open_macro_goal token ->
        postpone (token, "undetermined goal of a macro")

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
                (* Retrying a local clause runs outside the declaration's
                   erased position. Re-enter it only for an erased owner. *)
                Session.erased_position e
                  (Session.Ids.mem e.session.erased waiting.Session.definition)
                  (fun () ->
                    define_function ~trailing:waiting.trailing
                      ~written_in:waiting.written_in e waiting.definition_ctx
                      waiting.definition waiting.definition_token
                      waiting.clauses)
              in
              if final then Definition_ranges.final_attempt e check
              else check ())
            (List.rev ready))

(* A local pattern lambda can depend on the family of the pair in its
   expected result. Wait for the enclosing expression before splitting. *)
let local_pattern_lambda e (rhs : Parse.expr) =
  (not e.Session.shadowing)
  &&
  match rhs.form with
  | Parse.Lambda
      ({ type_ = None; visibility = Explicit; pattern = Some _; _ } :: _, _) ->
      true
  | _ -> false

(* The binder in [λ i → p i x] may be a path coordinate. Let the
   enclosing expression choose between a path and a function. *)
let rec delayed_local_lambda e (rhs : Parse.expr) =
  match rhs.form with
  | Parse.Paren inner when e.Session.shadowing ->
      Term.tick e.core;
      delayed_local_lambda e inner
  | Parse.Lambda
      ( { type_ = None; visibility = Explicit; pattern = None; names; _ } :: rest,
        body ) -> (
      (not e.shadowing)
      ||
      match (names, rest, body.form) with
      | [ name ], [], Parse.Raw_app (_ :: args) ->
          let rec applied = function
            | (point : Parse.expr) :: (_ :: _ as rest) -> (
                Term.tick e.core;
                match point.form with
                | Ident
                  when point.first = point.last
                       && String.equal
                            (Session.text e point.first)
                            (Session.text e name) ->
                    true
                | _ -> applied rest)
            | _ -> false
          in
          applied args
      | _ -> false)
  | _ -> false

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
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure) -> (
        let codomain =
          Eval.instantiate e.core closure (Term.VRigid (level, []))
        in
        match Eval.force e.core codomain with
        | Term.VPi _ -> last (level + 1) codomain
        | _ -> (level, Term.VPi (binder, domain, closure)))
    | other -> (level, other)
  in
  let level, result = last 0 (Term.global e.core id).Term.type_value in
  let expected = Eval.eval e.core [] term_type in
  match Unify.equate e.core level result expected with
  | () -> ()
  | exception Term.Mismatch ->
      Session.fail e token "Result type of a macro must be Term → TC ⊤"

(* A signature and an inferred definition both introduce a type for
   subsequent declarations. A where helper has a deeper nesting than
   its enclosing block. The instances of a let are registered separately. *)
let register_definition e ctx token id =
  (* Local functions can call each other and the enclosing definition.
     Give each its own withheld tree before any clause is installed. *)
  if
    e.Session.non_terminating_body && e.nesting > 0 && (not e.shadowing)
    && e.sealing = Session.Transparent
  then
    Session.withhold e id
      { Session.owner = Session.Non_terminating; withheld = None; eta = false };
  (match e.Session.macro_block with
  | Some nesting when nesting = e.nesting ->
      check_macro_type e token id;
      Session.Ids.replace e.session.macros id ()
  | _ -> ());
  match e.instance_block with
  | Some { block_nesting; block_local = false } when block_nesting = e.nesting
    ->
      e.instance_declared <- id :: e.instance_declared;
      Instances.register ~prefix:ctx.Context.level e token id
  | Some { block_nesting; block_local = true } when block_nesting = e.nesting ->
      let name = Term.short_name (Term.global e.core id).Term.name in
      if name <> "_" then (
        e.instance_declared <- id :: e.instance_declared;
        Instances.register_scoped e ctx token (Some name) id ctx.Context.level)
  | _ -> ()

(* Register each let variable before a sibling can quote it. Only a
   simple body is transparent to termination, as in Agda's substitution
   of let values. A function matching a record stays a call. *)
let register_let e id =
  let kind =
    match (Term.global e.Session.core id).Term.definition with
    | Term.Function { Term.tree = Some tree; _ } when Termination.inlinable tree
      ->
        Session.Ids.replace e.session.inline id ();
        Session.Inline_let
    | _ -> Session.Pattern_let
  in
  Session.Ids.replace e.session.let_values id kind
