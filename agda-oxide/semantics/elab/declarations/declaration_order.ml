let ignore_anonymous _ _ = ()

(* A [syntax] declaration can precede its target in the same block, like a
   fixity declaration. It waits until the target is declared. *)
let syntax e (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Syntax { name; arguments; notation } ->
      let target = Session.text e name in
      if Option.is_none (Scope.find e.Session.scope target) then
        e.delayed_syntax <-
          { Session.target; Session.declaration } :: e.delayed_syntax
      else Notations.declare e declaration.token name arguments notation
  | _ -> raise (Term.Internal "not a syntax declaration")

(* Consecutive clauses that differ only in their trailing face constraints,
   such as [f i (i = i0) = a] and [f i (i = i1) = b], define one system:
   [f i = λ { (i = i0) → a ; (i = i1) → b }]. Their common patterns must be
   written alike, and they must have no auxiliary declarations. *)
let face_systems e (clauses : (int * Parse.clause) list) =
  let split (clause : Parse.clause) =
    match clause.lhs.form with
    | Parse.Raw_app atoms
      when clause.with_patterns = [] && clause.rewrites = []
           && clause.using_ = [] && clause.withs = [] && clause.where_ = None
           && clause.rhs <> None -> (
        let face (atom : Parse.expr) =
          match atom.form with
          | Parse.Paren { form = Parse.Equal _; _ } -> true
          | _ -> false
        in
        let rec prefix = function
          | atom :: rest when not (face atom) ->
              let common, faces = prefix rest in
              (atom :: common, faces)
          | faces -> ([], faces)
        in
        match prefix atoms with
        | (_ :: _ as common), (_ :: _ as faces) when List.for_all face faces ->
            Some (common, faces)
        | _ -> None)
    | _ -> None
  in
  let spelling (atoms : Parse.expr list) =
    List.concat_map
      (fun (atom : Parse.expr) ->
        List.init
          (atom.last - atom.first + 1)
          (fun offset -> Session.text e (atom.first + offset)))
      atoms
  in
  let rec group = function
    | [] -> []
    | ((token, (clause : Parse.clause)) as entry) :: rest -> (
        match split clause with
        | None -> entry :: group rest
        | Some (common, faces) ->
            let written = spelling common in
            let rec gather alternatives = function
              | (_, (next : Parse.clause)) :: more as remaining -> (
                  match split next with
                  | Some (other, next_faces)
                    when List.equal String.equal (spelling other) written ->
                      gather ((next_faces, next) :: alternatives) more
                  | _ -> (List.rev alternatives, remaining))
              | [] -> (List.rev alternatives, [])
            in
            let alternatives, remaining = gather [ (faces, clause) ] rest in
            let first = List.hd common
            and last = List.nth common (List.length common - 1) in
            let body =
              List.map
                (fun (faces, (clause : Parse.clause)) ->
                  {
                    Parse.patterns = faces;
                    body = clause.rhs;
                    local_where = None;
                  })
                alternatives
            in
            let system : Parse.expr =
              {
                first = (List.hd faces).first;
                last = clause.lhs.last;
                form = Parse.Ext_lambda (None, body);
              }
            in
            let merged =
              {
                clause with
                lhs =
                  {
                    first = first.first;
                    last = last.last;
                    form = Parse.Raw_app common;
                  };
                rhs = Some system;
              }
            in
            (token, merged) :: group remaining)
  in
  group clauses

(* An interleaved block puts all clauses at the first clause's position,
   and all constructors at the first data body's position. Signatures
   stay in place, so a later signature does not enter an earlier scope. *)
let interleave e (inner : Parse.declaration list) =
  let order = ref [] in
  let emit group = order := group :: !order in
  let single entry = emit (ref [ entry ]) in
  let functions = ref (Scope.no_names ()) in
  let datatypes = ref (Scope.no_names ()) in
  let data_body (entry : Parse.declaration) name members =
    let spelling = Session.text e name in
    match Session.Names.find_opt spelling !datatypes with
    | None -> Session.fail e name ("missing type signature for " ^ spelling)
    | Some (_, _, constructors) ->
        if !constructors = None then single entry;
        constructors :=
          Some
            (List.rev_append members (Option.value !constructors ~default:[]))
  in
  let rec target (expr : Parse.expr) =
    Term.tick e.Session.core;
    match expr.form with
    | Parse.Arrow (_, body)
    | Parse.Pi (_, body)
    | Parse.Paren body
    | Parse.Erased_arrow (_, _, body) ->
        target body
    | Parse.Ident -> expr.first
    | Parse.Raw_app ({ form = Parse.Ident; first; _ } :: _) -> first
    | _ -> Session.unsupported e expr.first "an anonymous constructor target"
  in
  let anonymous (member : Parse.declaration) =
    match member.decl with
    | Parse.Signature { type_; _ } -> (
        let result = target type_ in
        match Session.Names.find_opt (Session.text e result) !datatypes with
        | None ->
            Session.fail e result "no matching data signature for constructor"
        | Some (name, _, _) ->
            let decl =
              Parse.Data
                {
                  erasure = None;
                  name;
                  params = [];
                  signature = None;
                  constructors = Some [];
                }
            in
            data_body { member with decl } name [ member ])
    | _ ->
        Session.unsupported e member.token
          "an anonymous constructor declaration"
  in
  List.iter
    (fun (entry : Parse.declaration) ->
      Term.tick e.core;
      match entry.decl with
      | Parse.Signature { names; _ } ->
          List.iter
            (fun name ->
              let spelling = Session.text e name in
              if Session.Names.mem spelling !functions then
                Session.fail e name ("duplicate signature for " ^ spelling);
              functions := Session.Names.add spelling (ref []) !functions)
            names;
          single entry
      | Parse.Clause clause -> (
          let head =
            match clause.lhs.form with
            | Parse.Ident -> clause.lhs.first
            | Parse.Raw_app ({ form = Parse.Ident; first; _ } :: _) -> first
            | _ ->
                Session.unsupported e entry.token "an interleaved clause head"
          in
          match Session.Names.find_opt (Session.text e head) !functions with
          | Some group ->
              if !group = [] then emit group;
              group := entry :: !group
          | None when clause.lhs.form = Parse.Ident -> single entry
          | None ->
              Session.fail e head
                ("missing type signature for " ^ Session.text e head))
      | Parse.Data { name; constructors = Some members; _ }
        when Lex.kind e.tokens name = Lex.Underscore ->
          List.iter anonymous members
      | Parse.Data { name; params; signature; constructors; _ } -> (
          if Option.is_some signature then (
            let spelling = Session.text e name in
            if Session.Names.mem spelling !datatypes then
              Session.fail e name ("duplicate signature for " ^ spelling);
            datatypes :=
              Session.Names.add spelling (name, params, ref None) !datatypes);
          match constructors with
          | None -> single entry
          | Some members -> data_body entry name members)
      | Parse.Record _ -> single entry
      | _ ->
          Session.unsupported e entry.token
            "a declaration in an interleaved mutual block")
    inner;
  let complete (entry : Parse.declaration) =
    match entry.decl with
    | Parse.Data ({ name; constructors = Some _; _ } as data) ->
        let _, params, members =
          Session.Names.find (Session.text e name) !datatypes
        in
        (* Agda reuses the data signature's binders even when a later
           constructor block spells its parameters differently. *)
        let params =
          if Option.is_some data.signature then params
          else
            List.map
              (fun (param : Parse.binding) ->
                {
                  param with
                  type_ = None;
                  erasure = None;
                  irrelevant = false;
                  tactic = None;
                })
              params
        in
        let constructors = Option.map List.rev !members in
        { entry with decl = Parse.Data { data with params; constructors } }
    | _ -> entry
  in
  List.fold_left
    (fun rest group -> List.rev_append (List.map complete !group) rest)
    [] !order

(* A notation competes with the other operators as soon as its target is
   declared. Queue later syntax for direct signatures in this block, using
   the same hook as syntax written before a target. Do not move a signature
   or cross the boundary of a nested declaration block. *)
let later_syntax e declarations =
  let is_syntax (d : Parse.declaration) =
    match d.decl with Parse.Syntax _ -> true | _ -> false
  in
  if not (List.exists is_syntax declarations) then []
  else
    let rec collect names queued = function
      | [] -> List.rev queued
      | (declaration : Parse.declaration) :: rest -> (
          match declaration.decl with
          | Parse.Signature { names = tokens; _ } ->
              collect
                (List.fold_left
                   (fun acc token ->
                     Session.Spellings.add (Session.text e token) acc)
                   names tokens)
                queued rest
          | Parse.Syntax { name; _ } ->
              let target = Session.text e name in
              if
                Session.Spellings.mem target names
                && Option.is_none (Scope.find e.Session.scope target)
              then
                collect names
                  ({ Session.target; Session.declaration } :: queued)
                  rest
              else collect names queued rest
          | _ -> collect names queued rest)
    in
    collect (Session.Spellings.of_list []) [] declarations

(* Agda's mkFunDef inserts an underscore signature for a bare definition.
   A postponed pattern lambda must capture its own name before the enclosing
   use supplies its telescope. Keep direct inference for ordinary names
   absent from the body. Mixfix calls may use only parts of the name. *)
let declare_local_lambda e ctx (clause : Parse.clause) =
  match (clause.lhs, clause.rhs) with
  | ( { form = Parse.Ident; first; last },
      Some ({ form = Parse.Ext_lambda _; _ } as rhs) )
    when first = last && clause.where_ = None && clause.withs = []
         && clause.rewrites = [] && clause.using_ = []
         && clause.with_patterns = [] && clause.catchall = None ->
      let name = Session.text e first in
      let rec mentions i =
        i <= rhs.last
        &&
        (Term.tick e.core;
         Lex.matches e.tokens i name || mentions (i + 1))
      in
      if String.contains name '_' || mentions rhs.first then
        Definitions.declare_signature e ctx ~postulate:false first
          { Parse.first; last; form = Parse.Underscore }
  | _ -> ()

(* What a block's loop keeps between two of its declarations, besides the
   state: the outer values it restores at its end, the [syntax] declarations
   it queued, and the context with the names hidden so far. A checkpoint
   taken at a boundary of the root's top level resumes from one. *)
type frame = {
  outer_fixities : Mixfix.fixity Session.Names.t;
  outer_polarities : Session.occurrence list Session.Names.t;
  outer_delayed : Session.delayed_syntax list;
  outer_postponed : Session.postponed_definition list option;
  queued : Session.delayed_syntax list;
  frame_ctx : Session.ctx;
  frame_hidden : string list;
}

(* Elaborate declarations in order. Return the context in which the names
   they define hide variables of the same name, and those names. [boundary]
   sees each remaining list before its first declaration, and [resume]
   continues a loop from such a boundary in place of its start. *)
let check ?boundary ?resume
    ~(declare_one :
        ?postulate_mode:[ `Instance | `Instance_block | `Ordinary ] ->
        ?before_final_clauses:(Session.ctx -> unit) ->
        Session.state ->
        Session.ctx ->
        Parse.declaration ->
        unit) ~keyword ~postulate_mode ~before_retry e ctx
    (list : Parse.declaration list) (on_anonymous @ local) =
  (* Cubical systems and projected definitions need the enclosing
     expression even before their first check. *)
  let before_final_clauses =
    match before_retry with
    | Some _ when Options.cubical e.Session.options <> `None -> before_retry
    | _ -> None
  in
  let start =
    match resume with
    | Some (frame, _) -> frame
    | None ->
        let outer_fixities = e.fixities in
        e.fixities <- Session.declared_fixities e outer_fixities list;
        (* A keyword block shares the POLARITY pragmas of the block around
           it, which looked into it. *)
        let outer_polarities = e.polarity_pragmas in
        if not keyword then
          e.polarity_pragmas <- Declaration_warnings.polarities e list;
        let outer_delayed = e.delayed_syntax in
        let queued = later_syntax e list in
        e.delayed_syntax <- queued;
        let outer_postponed = e.postponed_definitions in
        e.postponed_definitions <- Some [];
        {
          outer_fixities;
          outer_polarities;
          outer_delayed;
          outer_postponed;
          queued;
          frame_ctx = ctx;
          frame_hidden = [];
        }
  in
  let list = match resume with Some (_, rest) -> rest | None -> list in
  let queued = start.queued in
  let ctx = ref start.frame_ctx in
  let hidden = ref start.frame_hidden in
  (* A later use can determine a local record's carrier or the domain
     of an interval pattern. Replay the whole group in its written scope
     so a later declaration may constrain the type but cannot add names. *)
  let waiting_projections = ref [] in
  let local_path (ctx : Session.ctx) id =
    let target = ref (Term.global e.core id).Term.type_value in
    for slot = 0 to ctx.Context.level - 1 do
      target :=
        Session.instantiate_pi e !target
          (Context.slot_value e.Session.core ctx slot)
    done;
    match Eval.force e.core !target with
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, body) ->
        Definitions.pending_path_domain e ctx domain body
    | _ -> false
  in
  let step token =
    Definitions.retry_postponed_definitions ~final:false e;
    (* Cached instances serve repeated demands within one declaration.
       Release them before the next one retains more values. *)
    Term.release_instances e.Session.core;
    (* Outside let, a definition cannot take the name of a variable that is
       bound around it: a pattern variable or a module parameter. *)
    if not e.shadowing then
      List.iter
        (fun name ->
          if Context.lookup !ctx name >= 0 then
            Session.fail e token
              ("duplicate definition of " ^ name
             ^ ": it is a variable bound here"))
        e.defined;
    ctx := Context.hide e.defined !ctx;
    hidden := e.defined @ !hidden;
    e.defined <- [];
    Session.conceal e
  in
  (* A literal record pattern binds its fields immediately in a let. It
     cannot be grouped with the clauses of a surrounding definition. *)
  let record_binding (clause : Parse.clause) =
    e.shadowing
    && match clause.lhs.form with Record_expr _ -> true | _ -> false
  in
  let rec loop (list : Parse.declaration list) (on_anonymous @ local) =
    (match (boundary, list, !waiting_projections) with
    | Some reach, _ :: _, [] ->
        reach list { start with frame_ctx = !ctx; frame_hidden = !hidden }
    | _ -> ());
    let prefix =
      match list with
      | { decl = Parse.Pragma; token } :: _ ->
          Pragmas.pragma_words (Pragmas.pragma_body e token)
      | _ -> []
    in
    match list with
    | [] -> ()
    | { decl = Parse.Clause clause; token } :: rest when record_binding clause
      ->
        if
          clause.withs <> [] || clause.rewrites <> [] || clause.using_ <> []
          || clause.with_patterns <> [] || clause.where_ <> None
          || clause.rhs = None || clause.catchall <> None
        then Session.fail e token "not a valid let binding";
        Definitions.pattern_binding e !ctx token clause;
        step token;
        loop rest on_anonymous
    | first :: _
      when match first.decl with
           | Parse.Clause _ -> true
           | Parse.Pragma -> prefix = [ "CATCHALL" ]
           | _ -> false ->
        (* A where helper sees preceding imports and opens. Declare it at
           its own position so they can also expose name conflicts. *)
        (match (before_retry, list, e.pending) with
        | Some _, [ { decl = Parse.Clause clause; _ } ], []
          when Session.Spellings.is_empty e.declared ->
            declare_local_lambda e !ctx clause
        | _ -> ());
        let rec run clauses pending = function
          | ({ decl = Parse.Pragma; token } : Parse.declaration) :: rest
            when Pragmas.is_catchall e token -> (
              match pending with
              | None -> run clauses (Some token) rest
              | Some _ ->
                  Pragmas.invalid_catchall e token;
                  run clauses pending rest)
          | ({ decl = Parse.Clause clause; token } : Parse.declaration) :: rest
            when not (record_binding clause) ->
              (* Agda retains no pragma range on the first clause. *)
              let clause =
                match pending with
                | Some _ when clauses <> [] ->
                    { clause with catchall = pending }
                | _ -> clause
              in
              run ((token, clause) :: clauses) None rest
          | rest ->
              Option.iter (Pragmas.invalid_catchall e) pending;
              (List.rev clauses, rest)
        in
        let clauses, rest = run [] None list in
        let clauses =
          List.map
            (fun (token, clause) -> (token, clause, Patterns.lhs e !ctx clause))
            (face_systems e clauses)
        in
        if Session.navigating e then
          List.iter
            (fun (_, (source : Parse.clause), lhs) ->
              (* Projections in a clause head, as [fst (f x) = …]. *)
              let rec fields = function
                | Patterns.Lhs_field (inner, id :: _, (atom : Parse.expr), _) ->
                    Session.note_components e atom;
                    Session.note_global e atom.last id;
                    fields inner
                | Patterns.Lhs_field (inner, [], _, _) -> fields inner
                | Patterns.Lhs_name _ | Patterns.Lhs_ellipsis -> ()
              in
              fields lhs;
              (* Postfix projections in a clause head, as [p .fst = …]. *)
              let rec postfix (expr : Parse.expr) =
                match expr.form with
                | Parse.Raw_app atoms -> List.iter postfix atoms
                | Parse.Paren inner -> postfix inner
                | Parse.Dot ({ form = Parse.Ident; _ } as field) -> (
                    match Session.field_of e !ctx field with
                    | Some (projection, _) ->
                        Session.note_global e field.last projection
                    | None -> ())
                | _ -> ()
              in
              postfix source.lhs;
              match Patterns.lhs_root lhs with
              | Some (name, head) ->
                  Option.iter
                    (fun id -> Session.note_global e head id)
                    (Definitions.function_of e name)
              | None -> ())
            clauses;
        (* As upstream postpones a where definition stuck on a split, a
           final copattern definition sees the enclosing use first. The
           use can fix the record's parameters before a field splits. *)
        (match (before_retry, rest, e.pending) with
        | Some use, [], [ (id, _) ]
          when clauses <> []
               && Definitions.signature_open_count e id > 0
               && List.for_all
                    (fun ((_, (source : Parse.clause), lhs) as clause) ->
                      (Copatterns.projected clause
                      || Option.is_some before_final_clauses
                         &&
                         match source.rhs with
                         | Some { form = Parse.Ext_lambda (_, clauses); _ } ->
                             List.for_all Expression.face_clause clauses
                         | _ -> false)
                      &&
                      match Patterns.lhs_root lhs with
                      | Some (name, _) ->
                          Definitions.function_of e name = Some id
                      | None -> false)
                    clauses ->
            use !ctx
        | _ -> ());
        (match (before_retry, rest, e.pending) with
        | Some _, _ :: _, [ ((id, _) as entry) ]
          when e.defer_local_types && (not e.shadowing)
               && (not e.irrelevant_body) && e.compile_time = 0 && clauses <> []
               && List.for_all
                    (fun ((_, (source : Parse.clause), lhs) as clause) ->
                      Copatterns.projected clause
                      && source.where_ = None
                      &&
                      match Patterns.lhs_root lhs with
                      | Some (name, _) ->
                          name <> "_"
                          && Definitions.function_of e name = Some id
                      | None -> false)
                    clauses
               && ((Option.is_some before_final_clauses && local_path !ctx id)
                  || Definitions.signature_open_count e id > 0) ->
            waiting_projections :=
              ( entry,
                !ctx,
                Definitions.current_scope e,
                e.field_notations,
                clauses )
              :: !waiting_projections;
            e.pending <- []
        | _ -> Definitions.define_clauses e !ctx clauses on_anonymous);
        (match clauses with (token, _, _) :: _ -> step token | [] -> ());
        loop rest on_anonymous
    | { decl = Parse.Pragma; _ }
      :: ({ decl = Parse.Signature _; _ } as signature)
      :: rest
      when prefix = [ "TERMINATING" ] && Pragmas.terminating_allowed e ->
        (* Agda assumes the mutual group of a TERMINATING definition
           terminates. Its clauses are checked and reduce as usual. *)
        declare_one ~postulate_mode e !ctx signature;
        List.iter
          (fun (id, _) ->
            Session.Ids.replace e.session.assumed_terminating id ())
          e.pending;
        step signature.token;
        loop rest on_anonymous
    | { decl = Parse.Pragma; _ }
      :: ({ decl = Parse.Clause clause; _ } :: _ as rest)
      when prefix = [ "TERMINATING" ]
           && Pragmas.terminating_allowed e
           && Option.is_some
                (Definitions.function_of e (Session.text e clause.lhs.first)) ->
        (* Between a signature and its first clause, the pragma marks the
           function that the clause defines. *)
        Option.iter
          (fun id -> Session.Ids.replace e.session.assumed_terminating id ())
          (Definitions.function_of e (Session.text e clause.lhs.first));
        loop rest on_anonymous
    | { decl = Parse.Pragma; _ }
      :: ({
            decl =
              ( Parse.Unquote { kind = Parse.Unquote_decl; _ }
              | Parse.Block (Parse.Mutual, _) );
            _;
          } as unquote)
      :: rest
      when prefix = [ "TERMINATING" ] && Pragmas.terminating_allowed e ->
        e.session.terminating_scope <- true;
        Fun.protect
          ~finally:(fun () -> e.session.terminating_scope <- false)
          (fun () -> loop [ unquote ] on_anonymous);
        loop rest on_anonymous
    | { decl = Parse.Pragma; token }
      :: ({ decl = Parse.Signature { names; _ }; _ } as signature)
      :: ({ decl = Parse.Clause clause; _ } :: _ as rest)
      when prefix = [ "NON_TERMINATING" ]
           && Pragmas.non_terminating_signature e
           && List.exists
                (fun name ->
                  String.equal (Session.text e name)
                    (Session.text e clause.lhs.first))
                names ->
        (* Seal the whole signature before any clause can expose the body
           of a sibling to conversion. Pending names are in reverse order. *)
        declare_one ~postulate_mode e !ctx signature;
        if List.rev_map snd e.pending <> names then
          Session.unsupported e token "NON_TERMINATING in a mutual group";
        List.iter
          (fun (id, _) ->
            Session.withhold e id
              {
                Session.owner = Session.Non_terminating;
                Session.withheld = None;
                Session.eta = false;
              })
          e.pending;
        step signature.token;
        loop rest on_anonymous
    | ({ decl = Parse.Syntax _; _ } as declaration) :: rest
      when List.exists
             (fun delayed -> delayed.Session.declaration == declaration)
             queued ->
        loop rest on_anonymous
    | declaration :: rest ->
        let before_final_clauses =
          if rest = [] then before_final_clauses else None
        in
        declare_one ~postulate_mode ?before_final_clauses e !ctx declaration;
        step declaration.token;
        loop rest on_anonymous
  in
  loop list on_anonymous;
  (* A where function with a missing type can be waiting for the
     enclosing expression to decide whether its patterns bind ordinary
     arguments or interval points. Supply that use before the last retry. *)
  (match (before_retry, e.postponed_definitions) with
  | Some use, Some (_ :: _) ->
      use !ctx;
      (* The enclosing use can determine the instance for a literal index.
         Settle it and its equations before splitting the projected domain.
         Leave unresolved constraints for the ordinary final checks. *)
      if
        Options.cubical e.options <> `None
        && e.instance_obligations <> []
        && Term.postponed e.core <> []
      then Metas.settle_pending ~defer:true e
        (* In two-level code a neutral argument can prune the result meta.
         Retry on the reduced spine before asking for the motive sort. *)
      else if Options.two_level e.options then Metas.retry_equations e
  | _ -> ());
  (match !waiting_projections with
  | [] -> ()
  | waiting ->
      Option.iter (fun use -> use !ctx) before_retry;
      List.iter
        (fun (entry, inner, written, notations, clauses) ->
          let outer = e.field_notations in
          e.field_notations <- notations;
          e.pending <- entry :: e.pending;
          Fun.protect
            ~finally:(fun () -> e.field_notations <- outer)
            (fun () ->
              Definitions.in_scope e written (fun () ->
                  Definitions.define_clauses e inner clauses ignore_anonymous)))
        (List.rev waiting));
  Definitions.retry_postponed_definitions ~final:true e;
  e.postponed_definitions <- start.outer_postponed;
  e.fixities <- start.outer_fixities;
  e.polarity_pragmas <- start.outer_polarities;
  (* A keyword block shares the names of the block around it. *)
  (match e.delayed_syntax with
  | { Session.declaration; _ } :: _ when not keyword -> (
      match declaration.decl with
      | Parse.Syntax { name; _ } ->
          Session.fail e name ("not in scope: " ^ Session.text e name)
      | _ -> raise (Term.Internal "delayed syntax declaration"))
  | waiting -> e.delayed_syntax <- waiting @ start.outer_delayed);
  (!ctx, !hidden)
