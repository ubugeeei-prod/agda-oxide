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
      let marked = e.non_terminating_body in
      let check = Definition_ranges.scoped_body e unfolding.block check in
      e.non_terminating_body <- seal.owner = Session.Non_terminating;
      e.sealing <- sealing;
      Fun.protect
        ~finally:(fun () ->
          e.non_terminating_body <- marked;
          e.sealing <- outer)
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
        | [] ->
            let term, type_ = Expression.infer e ctx rhs in
            (* An inferred constructor alias instantiates its remaining
               leading hidden fields once. All uses share that choice.
               A function alias keeps its original telescope. *)
            let rec constructor = function
              | Term.Con _ -> true
              | Term.App (head, _) ->
                  Term.tick e.core;
                  constructor head
              | _ -> false
            in
            if constructor term then Heads.insert_implicit e ctx term type_
            else (term, type_)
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
      let id =
        Session.add_function e ctx name (Binders.local_type e ctx type_)
      in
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
      (Binders.local_type e ctx type_)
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

let define_group = Definition_groups.define_group

let let_pattern e ctx name lhs (clause : Parse.clause) =
  e.Session.shadowing && clause.withs = [] && clause.rewrites = []
  && clause.using_ = [] && clause.with_patterns = [] && clause.where_ = None
  && clause.rhs <> None
  &&
  (* A bare name introduces a local definition even when it shadows
     a constructor or a pattern synonym. An applied head is a pattern. *)
  match (Scope.find e.scope name, lhs) with
  | ( Some { entity = Session.Constructors _ | Session.Synonym _; _ },
      Patterns.Lhs_name (_, _, _ :: _) ) ->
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
let let_function ?(inferred = false) e ctx head
    (clauses : (int * Parse.clause * Patterns.lhs) list) =
  match clauses with
  | [ (_, clause, Patterns.Lhs_name (_, _, arguments)) ]
    when clause.withs = [] && clause.rewrites = [] && clause.using_ = []
         && clause.with_patterns = [] && clause.where_ = None
         && clause.rhs <> None ->
      if inferred then
        List.iter
          (fun tree ->
            ignore
              (Patterns.let_argument ~signed:false e
                 (Patterns.argument_pattern e ctx tree)
                : Session.arg_pattern))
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

(* The variables in scope of a dotted let's value. Agda checks the value under
   the binding's modality. Only variables already in scope become relevant.
   The value's own binders keep their declared relevance. *)
let relevant_context (ctx : Session.ctx) =
  let relevant (binder : Term.binder) =
    if binder.irrelevant then { binder with Term.irrelevant = false }
    else binder
  in
  { ctx with binders = List.map relevant ctx.binders }

(* Check the clauses of [id], the definition that [name] stands for, in its
   own modality. *)
let define_in_modality (e : Session.state) ctx id name head clauses =
  let outer = e.irrelevant_body and captured = e.captured_patterns in
  let is_irrelevant = Session.Ids.mem e.session.irrelevant id in
  let is_erased = Session.Ids.mem e.session.erased id in
  if is_irrelevant then e.irrelevant_body <- true;
  let body_ctx =
    if e.shadowing && is_irrelevant then (
      e.captured_patterns <- Term.global_count e.core;
      relevant_context ctx)
    else ctx
  in
  Fun.protect
    ~finally:(fun () ->
      e.irrelevant_body <- outer;
      e.captured_patterns <- captured)
    (fun () ->
      (* The clauses of an erased definition are checked in
         compile-time mode. *)
      Session.erased_position e is_erased (fun () ->
          checking_body e id (fun () ->
              define_group ~let_clause:e.shadowing e body_ctx id name head
                clauses)))

(* Define a let-bound function with a signature. A let is not recursive: as
   Agda's [letToAbstract] unbinds it, a let-bound function's own name stands
   in its clauses for what it stood for around the let. *)
let define_signed_let e ctx id name head clauses =
  let_function e ctx head clauses;
  let own = e.Session.scope in
  e.scope <-
    (match Scope.find e.let_outer name with
    | Some entry -> Scope.add own name entry
    | None -> Scope.remove own name);
  define_in_modality e ctx id name head clauses;
  match Scope.find own name with
  | Some entry ->
      register_let e id;
      e.defined <- name :: e.defined;
      e.scope <- Scope.add e.scope name entry
  | None -> ()

(* Whether a clause is only a name and its value. *)
let is_bare lhs (clause : Parse.clause) =
  (match lhs with Patterns.Lhs_name (_, _, []) -> true | _ -> false)
  && clause.withs = [] && clause.rewrites = [] && clause.using_ = []
  && clause.with_patterns = []

(* Define [name], which has no signature, by its [clauses]. *)
let define_inferred e ctx name head clauses (on_binding @ local) =
  shadow_completed_let e name ~signature:false;
  if Session.Spellings.mem name e.Session.declared then
    Session.fail e head ("duplicate definition of " ^ name);
  match clauses with
  | [ (_, clause, lhs) ] when is_bare lhs clause ->
      if e.sealing <> Session.Transparent && not e.shadowing then
        missing_sealed_signature e head name;
      if name <> "_" then Session.fresh e head name Session.Definition;
      let id = infer_definition e ctx name head clause in
      if name = "_" || e.shadowing then on_binding name head id
  | [ (_, clause, Patterns.Lhs_name (_, _, (_ :: _ as arguments))) ]
    when e.shadowing && name <> "_" ->
      let_function ~inferred:true e ctx head clauses;
      Session.fresh e head name Session.Definition;
      ignore (infer_definition ~arguments e ctx name head clause : int)
  | _ -> Session.fail e head ("missing type signature for " ^ name)

(* The first clauses that define [name], and the ones that follow. A signed let
   groups all of its clauses and must have exactly one. Consecutive inferred
   bindings are [separate]. *)
let own_clauses name ~separate clauses =
  let continues ((_, clause, lhs) : int * Parse.clause * Patterns.lhs) =
    match Patterns.lhs_root lhs with
    | None -> true
    | Some (other, _) ->
        String.equal other name && ((not separate) || clause.with_patterns <> [])
  in
  let rec own taken = function
    | clause :: rest when continues clause -> own (clause :: taken) rest
    | rest -> (List.rev taken, rest)
  in
  match clauses with
  (* The first clause already supplied this root. Reuse the list
     when there is no following clause to group. *)
  | [] | [ _ ] -> (clauses, [])
  | first :: following -> own [ first ] following

let rec define_clauses e ctx clauses (on_binding @ local) =
  match clauses with
  | [] -> ()
  | (token, clause, lhs) :: following -> (
      let before = e.Session.defined in
      let define_rest = function
        | [] -> ()
        | rest ->
            define_clauses e (after_let_group e ctx before) rest on_binding
      in
      match Patterns.lhs_root lhs with
      | None -> Session.fail e token "an ellipsis needs a preceding with clause"
      | Some (name, head) when let_pattern e ctx name lhs clause ->
          (* Each binding expands its own pattern synonyms before the
             record and relevance checks, even with the same head. *)
          pattern_binding e ctx head clause;
          define_rest following [@nontail]
      | Some (name, head) ->
          let signed = function_of e name in
          let separate =
            match lhs with
            | Patterns.Lhs_name ("_", _, []) -> true
            | _ -> e.shadowing && Option.is_none signed
          in
          let own, rest = own_clauses name ~separate clauses in
          (match signed with
          | Some id ->
              if e.shadowing then define_signed_let e ctx id name head own
              else define_in_modality e ctx id name head own;
              if name = "_" || e.shadowing then on_binding name head id
          | None -> define_inferred e ctx name head own on_binding);
          define_rest rest [@nontail])

(* A [@(tactic t)] attribute belongs to a field or a function type's binder;
   agx refuses it on any other declaration. *)
let refuse_tactic e = function
  | None -> ()
  | Some (tactic : Parse.expr) ->
      Session.unsupported e tactic.first
        "a tactic attribute outside a record's fields"

(* Check the type of a signature, and answer it with its sort. *)
let signature_type (e : Session.state) ctx ~mark ~postulate ~sorts type_ =
  (* Like upstream, what a type signature declares, such as a
     pattern-matching lambda, does not belong to an opaque block. *)
  let sealing = e.sealing in
  (match sealing with
  | Session.Sealing_opaque _ -> e.sealing <- Session.Transparent
  | _ -> ());
  let outer = e.core.Term.signature_mark in
  if e.defer_local_types && sealing <> Session.Transparent && not postulate then
    e.core.signature_mark <- mark;
  Fun.protect
    ~finally:(fun () ->
      e.sealing <- sealing;
      e.core.signature_mark <- outer)
    (fun () ->
      if e.shadowing && Option.is_some e.generalizing && not postulate then
        (* A typed let in a signature shares that signature's
           generalizable variables. Do not quantify them again. *)
        Session.erased_position e true (fun () ->
            Expression.check_type e ctx type_)
      else
        let term, sort, _ = Generalization.signature ~sorts e ctx type_ in
        (term, sort))

(* Settle the sizes that a signature left open. The constraints in [earlier]
   were there before it. *)
let settle_signature_sizes (e : Session.state) ~mark earlier =
  (* A sealed local signature must be complete before its body. *)
  if
    ((earlier = [] && e.nesting = 0)
    || (e.sealing <> Session.Transparent && not e.shadowing))
    && !(e.size_constraints) != earlier
    && Term.postponed e.core = []
  then
    Sizes.with_signature_constraints e earlier (fun () ->
        Sizes.solve ~signature:mark e ~default:false);
  Sizes.default_signature e mark

(* A dotted signature, with [irrelevant], declares an irrelevant definition:
   its clauses are checked as irrelevant, and it can only be used in irrelevant
   positions. *)
let declare_signature ?(irrelevant = false) ?(erased = false)
    ?(declared = ignore) (e : Session.state) ctx ~postulate name
    (type_ : Parse.expr) =
  let mark = Term.meta_count e.core in
  let is_size_postulate =
    postulate && ctx.Context.level > 0 && Sizes.active e
  in
  let earlier_sizes = !(e.size_constraints) in
  let term, sort =
    signature_type e ctx ~mark ~postulate ~sorts:is_size_postulate type_
  in
  if not postulate then settle_signature_sizes e ~mark earlier_sizes;
  (* A clause can determine its local assumptions as well as its own
     signature. The enclosing check owns their metavariable range.
     A size postulate still needs a known sort at this boundary. *)
  Metas.finish_declaration
    ~defer:((not postulate) || (e.defer_local_types && not is_size_postulate))
    e mark;
  if is_size_postulate && sort = Term.VSize_universe then
    Session.fail e name "cannot postulate a size in a parameterized module";
  (* A let annotation belongs to the expression. As for an unannotated
     let, its body may solve holes even inside an abstract or opaque block. *)
  let is_sealed =
    e.sealing <> Session.Transparent && not (e.shadowing || postulate)
  in
  if is_sealed then Metas.inherit_local_levels e mark;
  let limit = Term.meta_count e.core in
  let is_anonymous = (Lex.token e.tokens name).#kind = Lex.Underscore in
  let spelling = if is_anonymous then "_" else Session.text e name in
  if not is_anonymous then (
    shadow_completed_let e spelling ~signature:true;
    Session.fresh e name spelling Session.Definition);
  if is_sealed then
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
  if not is_anonymous then
    (* A let signature names the upcoming clause, but the old context
       variable remains visible until the right-hand side is checked. *)
    Session.declare
      ~hide:((not e.shadowing) || postulate)
      e spelling
      (Session.global_entity id ctx.level 0);
  declared id

let declare_variable e (ctx : Session.ctx) ~visibility ~irrelevant ~erased name
    (type_ : Parse.expr) =
  let variable =
    Session.add_generalizable e.Session.session
      {
        Session.variable = Session.text e name;
        Session.variable_tokens = e.tokens;
        Session.variable_path = e.path;
        Session.variable_scope = e.scope;
        Session.variable_section =
          (match e.sections with (id, _) :: _ -> id | [] -> -1);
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
      }
  in
  Session.fresh e name (Session.text e name) Session.Definition;
  Session.declare e (Session.text e name) variable
