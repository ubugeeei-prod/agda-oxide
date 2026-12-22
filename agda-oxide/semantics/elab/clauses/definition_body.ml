include Definition_clauses

let signature_open_count, signature_ranges, mutual_block_open =
  Definition_ranges.(signature_open_count, signature_ranges, mutual_block_open)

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
          (Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, []))))
  && Session.term_has_meta e (Eval.quote_signature e.core ctx.level domain)

(* A local [(x , (y , z))] can expose the outer record before its
   field family is known. As for a pattern lambda, let the enclosing
   use determine that family before attempting the nested split. *)
let pending_record_split e ctx domain (nodes : Session.node list) =
  match nodes with
  | {
      Session.patterns =
        {
          Session.visibility = Term.Explicit;
          Session.pattern = Session.P_con (_, fields, _);
          _;
        }
        :: _;
      _;
    }
    :: _
    when List.exists
           (fun (field : Session.arg_pattern) ->
             Term.tick e.Session.core;
             match field.Session.pattern with
             | Session.P_con _ -> true
             | _ -> false)
           fields -> (
      match Eval.force e.core domain with
      | Term.VDef (data, _ :: _) as record -> (
          match Session.datatype_of e data with
          | Some { Term.record = true; Term.defined = true; _ } ->
              let pending id = not (Session.Ids.mem e.session.kept_types id) in
              Metas.Dependencies.open_record_level e.core ctx.Context.level
                pending record
              || (not
                    (Metas.Dependencies.closed_record_domain e.core
                       ~block:e.unfolding.block pending record))
                 && Metas.solution_has_meta e ctx.level record
          | _ -> false)
      | _ -> false)
  | _ -> false

(* [written_in]: a postponed definition is checked again in the scope its
   clauses are written in. *)
let rec define_function ?(trailing = Session.As_written) ?written_in
    ?field_modules ?(defer_metas = false) ?(boundaries = []) (e : Session.state)
    ctx id token nodes =
  let written = Option.value written_in ~default:(current_scope e) in
  let postpone =
    match e.postponed_definitions with
    | None -> false
    | Some waiting ->
        e.nesting = 0
        && signature_open_count e id > 0
        && mutual_block_open e
             (id :: List.map (fun waiting -> waiting.Session.definition) waiting)
        (* As upstream's [CheckFunDef] constraint, a where helper whose
           split is stuck on a metavariable of its signature waits for
           the enclosing clause's use, as [go m] fixes [_ ∈ y ∷ []]. *)
        || e.defer_local_types && (not e.shadowing) && e.compile_time = 0
           && Option.is_none field_modules
           (* An earlier helper can still be pending. On a nonfinal
              retry an index may also have moved to a later helper's
              meta even though this signature's range has closed. *)
           && (waiting <> [] || Option.is_some written_in
              || signature_open_count e id > 0)
  in
  let mark = Term.meta_count e.core in
  let global = Term.global e.core id in
  let target =
    ref
      (Session.instantiate_prefix e ctx ctx.Context.level global.Term.type_value)
  in
  (match (global.type_, nodes) with
  | ( Term.Meta m,
      [
        ({ Session.body = Some ({ Parse.form = Parse.Ident; _ } as rhs); _ } as
         node);
      ] )
    when ctx.level = 0 && (not e.shadowing)
         && (not (Term.meta_solved e.core m))
         && List.exists
              (fun (owner, start, limit) ->
                owner = id && start <= m && m < limit)
              e.deferred
         && node.patterns = [] && node.withs = [] && node.rewrites = []
         && node.using_ = [] && node.where_ = None ->
      Expression.infer_alias_type e ctx rhs !target
  | _ -> ());
  (* A local function with signature [_] can acquire its telescope
     from a later use. A constructor split on the unknown domain of
     [_ → _] likewise needs that use before trying the first clause.
     With no leading arguments a local with-clause still splits a
     scrutinee and needs the sort of the inferred motive. *)
  let pending_telescope =
    Option.is_none field_modules
    && e.defer_local_types && (not e.shadowing) && (not e.irrelevant_body)
    && (e.compile_time = 0 || Session.Ids.mem e.session.erased id)
    && Option.is_some e.postponed_definitions
    && (match nodes with
       | node :: _ ->
           node.Session.patterns <> []
           || node.withs <> []
              && Options.cubical e.options = `Full
              && Options.two_level e.options
       | [] -> false)
    &&
    match Eval.force e.core !target with
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _)
      when pending_record_split e ctx domain nodes ->
        true
    (* An erased helper with signature [_] also learns its arity from
       the enclosing use. Retry restores the owner's erased position. *)
    | Term.VFlex _ -> e.compile_time = 0 || Options.cubical e.options <> `None
    | _ when e.compile_time > 0 -> false
    | Term.VDef _ as path when Options.cubical e.options = `Full -> (
        (* Untyped lambda endpoints leave the carrier open. A later use
           can decide whether the next pattern binds an ordinary argument
           or another interval. Retry the whole clause with its boundaries. *)
        match (nodes, Session.path_type e path) with
        | ( { Session.patterns = first :: second :: _; _ } :: _,
            Some (_, family, _, _) )
          when first.Session.visibility = Term.Explicit
               && second.Session.visibility = Term.Explicit -> (
            Term.tick e.core;
            let result =
              Eval.apply e.core family (Term.VRigid (ctx.level, []))
            in
            match Eval.force e.core result with
            | Term.VFlex _ -> true
            | _ -> false)
        | _ -> false)
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, body)
      when (match nodes with
           | { Session.patterns = _ :: _ :: _; _ } :: _ -> true
           | {
               Session.patterns =
                 [
                   {
                     Session.visibility = Term.Explicit;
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
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _)
      when Options.cubical e.options = `Full -> (
        match nodes with
        | {
            Session.patterns = { Session.pattern = Session.P_con _; _ } :: _;
            _;
          }
          :: _ -> (
            match Eval.force e.core domain with
            | Term.VFlex _ -> true
            | _ ->
                (* A fibrant split also needs the sort of its motive.
                   The enclosing expression can supply the missing result
                   before the ordinary split and coverage checks run. *)
                let rec pending_result level type_ =
                  match Eval.force e.core type_ with
                  | Term.VFlex _ -> true
                  | Term.VPi (_, _, body) ->
                      Term.tick e.core;
                      pending_result (level + 1)
                        (Eval.instantiate e.core body (Term.VRigid (level, [])))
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
    if
      pending_telescope
      || postpone && e.defer_local_types && (not e.shadowing)
         && e.compile_time = 0 && (not e.irrelevant_body)
         && Definition_ranges.nested_split e id nodes
    then raise (Clauses.Stuck_split (token, "undetermined function type"));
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
    match Unify.undo_on_error e.core compile with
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
  let defer = declaration_deferral e ~defer_metas in
  (* At a nested point such as node (node x), the outer clause can
     run during splitting. The inner call still waits for this tree.
     Only the final transparent definition can close its group here. *)
  let wait_for =
    match e.pending with
    | [ (owner, _) ]
      when owner = id
           && Term.postponed e.core <> []
           && e.nesting = 0 && e.deferred = [] && defer = None
           && not (Session.Ids.mem e.session.seals id) ->
        let rec higher = function
          | Term.Bind rest | Term.Bound (_, rest) -> higher rest
          | Term.Split { data; branches; _ } ->
              (* The coordinate may live in a record field. Its first
                 face can wait for a split on the next field. *)
              Session.Ids.mem e.session.higher_inductive data
              || Iarray.exists
                   (function
                     | Some (_, branch) ->
                         Term.tick e.core;
                         higher branch
                     | None -> false)
                   branches
          | _ -> false
        in
        (* In a mixed copattern branch, the proof of a field may
           mention an earlier field through the owner's applied name.
           Keep the same final conversion check after termination. *)
        let mixed (node : Session.node) =
          match node.body with
          | Some { form = Parse.Ext_lambda (_, { patterns; _ } :: _); _ } ->
              (* Mixed branches move trailing arguments of the receiver
                 before the projection in the field clause. *)
              List.exists
                (fun (pattern : Parse.expr) ->
                  Term.tick e.core;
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
  let pending_argument ~own = function
    | Term.EApp operand -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core operand) with
        | Term.VBlocked (head, Term.EProj _ :: _, blocker) ->
            head >= 0
            && (if own then head = id else head <> id)
            && blocker = Term.undefined head
            && Session.is_pending e head
        | _ -> false)
    | _ -> false
  in
  let blocked ~own = function
    | Term.VFlex (_, spine) -> List.exists (pending_argument ~own) spine
    | _ -> false
  in
  (* The last transparent owner can supply its own pending telescope
     or projected call. Retry the declaration's full range at group closure,
     before termination inspects the instantiated clauses. *)
  let waits_for_body () =
    match e.pending with
    | [ (owner, _) ]
      when owner = id && e.deferred = []
           && not (Session.Ids.mem e.session.seals id) ->
        List.exists
          (fun (eq : Term.postponed) ->
            Term.tick e.core;
            match (eq.left, eq.right) with
            | Term.VBlocked (head, _, blocker), Term.VPi _ ->
                head = id
                && blocker = Term.undefined id
                && (not eq.guarded)
                && Options.cubical e.options = `None
            | _ ->
                (not eq.guarded)
                && (blocked ~own:true eq.left || blocked ~own:true eq.right))
          (Term.postponed e.core)
    | _ -> false
  in
  if
    e.nesting = 0 && defer = None
    && Option.is_none e.cumulative_mutual
    && (Definition_ranges.inferred_mutual_body e id token mark
       || Term.postponed e.core <> []
          && (waits_for_body ()
             || e.constructor_obligations <> []
                && Option.fold ~none:false
                     ~some:(fun split -> Metas.pending_motive ~split e id)
                     (Definition_ranges.split_argument e ctx.level tree)
             || mutual_block_open e [ id ]
                && (Metas.pending_motive e id
                   || List.exists
                        (fun (eq : Term.postponed) ->
                          Term.tick e.core;
                          (not eq.guarded)
                          && (blocked ~own:false eq.left
                             || blocked ~own:false eq.right))
                        (Term.postponed e.core))))
  then (
    Metas.finish_declaration ~defer:true e mark;
    e.deferred <-
      (id, mark, Term.meta_count e.core)
      :: List.fold_left
           (fun acc (first, limit) -> (id, first, limit) :: acc)
           e.deferred also)
  else Metas.finish_declaration ?wait_for ?defer ~owner:id e mark ~also;
  install_function e id ctx.Context.level tree;
  (match tree with Term.Body _ -> Session.capture_let_value e id | _ -> ());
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
      match Term.postponed e.core with
      | [] -> ()
      | eq :: rest ->
          Term.tick e.core;
          if
            (not (Metas.waits_on_goal e eq))
            && not (Unify.convertible e.core eq.Term.level eq.left eq.right)
          then Session.fail e eq.origin "unsolved constraint";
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
              if final then (
                let outer = e.postponed_definitions in
                e.postponed_definitions <- None;
                Fun.protect check ~finally:(fun () ->
                    e.postponed_definitions <- outer))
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
   its enclosing block. Local instances are registered separately. *)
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
  | Some nesting when nesting = e.nesting ->
      e.instance_declared <- id :: e.instance_declared;
      Instances.register ~prefix:ctx.Context.level e token id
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
