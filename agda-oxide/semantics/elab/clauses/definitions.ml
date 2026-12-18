include Definition_body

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

let infer_definition ?(arguments = []) e ctx name token (clause : Parse.clause)
    =
  match clause.rhs with
  | Some rhs ->
      let mark = Term.meta_count e.Session.core in
      let infer ctx =
        (* The inferred owner has no signature in scope while its where
           declarations are checked. Check its name in their scope too. *)
        if Option.is_some clause.where_ && name <> "_" then
          Session.fresh e token name Session.Definition;
        match arguments with
        | [] when e.defer_local_types && local_pattern_lambda e rhs ->
            let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
            (Expression.postpone_lambda e ctx rhs expected, expected)
        | []
          when e.defer_local_types
               && Options.cubical e.options = `Full
               && delayed_local_lambda e rhs ->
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
      install_function e id ctx.level (Term.Body term);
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
  let mark = Term.meta_count e.Session.core in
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
    if count = 0 then tree else bound (count - 1) (Term.Bind tree)
  in
  Session.install e value (bound ctx.level (Term.Body term));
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
        | _ -> raise (Term.Internal "let pattern variable"));
        register rest
    | [] -> raise (Term.Internal "let pattern scope")
  in
  register e.defined;
  ignore token

(* Define a function from its clauses. Clauses that project the result
   define it field by field, each field as a function of its own. *)
let rec define_group ?(allow_named = true) ?(defer_metas = false)
    ?(path_field = false) ?field_modules (e : Session.state) ctx id name head
    mine =
  let projected = List.exists Copatterns.projected mine in
  (* A result family stuck on a neutral argument can expose its record
     only after a constructor split. Require a written split so checking
     the resulting projection lambda cannot repeat the same problem. *)
  let split_before_projection () =
    let rec splits = function
      | Session.P_con ([ id ], children, _) ->
          Term.tick e.core;
          (not
             (Term.eta_record e.core (Session.constructor_of e id).Term.datatype))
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
    let candidate = function
      | [ Mixfix.Leaf { Parse.form = Ident; _ } ] ->
          Copatterns.nested_branches mine
      | args -> List.exists possible_split args
    in
    match mine with
    | (_, _, Patterns.Lhs_field (Patterns.Lhs_name (_, _, args), _, _, _)) :: _
      when candidate args -> (
        let target = ref (Term.global e.core id).Term.type_value in
        for slot = 0 to ctx.Context.level - 1 do
          target :=
            Session.instantiate_pi e !target
              (Context.slot_value e.core ctx slot)
        done;
        match Copatterns.open_result e ctx !target with
        | _, Term.VDef (data, _) -> Copatterns.branch_fields e ctx data mine
        | _, Term.VBlocked (family, _ :: _, blocker)
          when blocker = Term.rigid && family >= 0 -> (
            match Term.global e.core family with
            | { Term.definition = Term.Function _; sealed = false; _ } ->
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
    if not e.shadowing then remember_captures e id ctx;
    define_function ?field_modules ~defer_metas
      ~trailing:
        (if e.shadowing then Session.Let_binding else Session.As_written)
      e ctx id head
      (Patterns.build_nodes ~allow_named e ctx name mine None))
  else
    let mark = Term.meta_count e.core in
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
      | [] -> raise (Term.Internal "let declaration scope")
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
    match (Term.global e.Session.core id).Term.definition with
    | Term.Constructor { Term.datatype; _ } -> (
        match Session.datatype_of e datatype with
        | Some info -> info.Term.record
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
          (fun (argument : Session.arg_pattern) -> binder argument.pattern)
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
  | ((token, (clause : Parse.clause), first) as entry) :: following -> (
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
                       && ((not separate) || clause.with_patterns <> []) ->
                own (entry :: taken) rest
            | rest -> (List.rev taken, rest)
          in
          (* The first clause already supplied this root. Reuse its list
             when there is no following clause to group. *)
          let mine, rest =
            match following with
            | [] -> (clauses, [])
            | _ -> own [ entry ] following
          in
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
                  e.captured_patterns <- Term.global_count e.core;
                  let binders =
                    List.map
                      (fun (b : Term.binder) ->
                        if b.Term.irrelevant then
                          { b with Term.irrelevant = false }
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
  let mark = Term.meta_count e.Session.core in
  (* Like upstream, what a type signature declares, such as a
     pattern-matching lambda, does not belong to an opaque block. *)
  let sealing = e.sealing in
  (match sealing with
  | Session.Sealing_opaque _ -> e.sealing <- Session.Transparent
  | _ -> ());
  let check_size_postulate =
    postulate && ctx.Context.level > 0 && Sizes.active e
  in
  let pending_sizes = !(e.size_constraints) in
  let term, sort, _ =
    let outer = e.core.Term.signature_mark in
    if e.defer_local_types && sealing <> Session.Transparent && not postulate
    then e.core.signature_mark <- mark;
    Fun.protect
      ~finally:(fun () ->
        e.sealing <- sealing;
        e.core.signature_mark <- outer)
      (fun () ->
        if e.shadowing && Option.is_some e.generalizing && not postulate then
          (* A typed let in a signature shares that signature's
             generalizable variables. Do not quantify them again. *)
          let term, sort =
            Session.erased_position e true (fun () ->
                Expression.check_type e ctx type_)
          in
          (term, sort, 0)
        else Generalization.signature ~sorts:check_size_postulate e ctx type_)
  in
  if not postulate then (
    (* A sealed local signature must be complete before its body. *)
    if
      ((pending_sizes = [] && e.nesting = 0)
      || (sealing <> Session.Transparent && not e.shadowing))
      && !(e.size_constraints) != pending_sizes
      && Term.postponed e.core = []
    then
      Sizes.with_signature_constraints e pending_sizes (fun () ->
          Sizes.solve ~signature:mark e ~default:false);
    Sizes.default_signature e mark);
  (* A clause can determine its local assumptions as well as its own
     signature. The enclosing check owns their metavariable range.
     A size postulate still needs a known sort at this boundary. *)
  Metas.finish_declaration
    ~defer:((not postulate) || (e.defer_local_types && not check_size_postulate))
    e mark;
  if check_size_postulate && sort = Term.VSize_universe then
    Session.fail e name "cannot postulate a size in a parameterized module";
  if sealing <> Session.Transparent && not (e.shadowing || postulate) then
    Metas.inherit_local_levels e mark;
  let limit = Term.meta_count e.core in
  let anonymous = (Lex.token e.tokens name).#kind = Lex.Underscore in
  let spelling = if anonymous then "_" else Session.text e name in
  if not anonymous then (
    shadow_completed_let e spelling ~signature:true;
    Session.fresh e name spelling Session.Definition);
  (* A let annotation belongs to the expression. As for an unannotated
     let, its body may solve holes even inside an abstract or opaque block. *)
  if
    e.sealing <> Session.Transparent
    && (not e.shadowing) && (not postulate) && limit > mark
  then
    for meta = mark to limit - 1 do
      if not (Term.meta_solved e.core meta || Term.meta_frozen e.core meta) then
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
    (Term.global e.core id).Term.definition <- Term.Axiom;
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
          Session.variable_binder = Term.explicit "";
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
      Session.variable_level = ctx.level;
      Session.variable_names = ctx.names;
      Session.variable_telescope = ctx.telescope;
      Session.variable_type = type_;
      Session.variable_binder =
        {
          (Term.explicit (Session.text e name)) with
          Term.visibility;
          Term.irrelevant;
          Term.erased;
        };
    };
  session.generalizable_count <- index + 1;
  Session.fresh e name (Session.text e name) Session.Definition;
  Session.declare e (Session.text e name) (Session.Generalizable index)
