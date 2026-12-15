let pragma_body e token =
  let text = Session.text e token in
  if String.length text < 6 || not (String.ends_with ~suffix:"#-}" text) then
    Session.fail e token "malformed pragma";
  String.sub text 3 (String.length text - 6)

let pragma_words body =
  body
  |> String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c)
  |> String.split_on_char ' '
  |> List.filter (fun word -> word <> "")

include Builtin_signatures
include Intrinsic_bindings
include Builtin_datatypes
include Reflection_builtins
include Builtin_bindings

let refuse_unsupported e token =
  Option.iter
    (fun option -> Session.unsupported e token ("option " ^ option))
    (Options.unsupported e.Session.options)

(* The options of a module come from the flags of the library file that owns
   it and then from the OPTIONS pragmas that begin its file, applied in order.
   Agda refuses an unsafe setting under --safe after each of them, so a later
   pragma cannot take it back. Problems with the library file are reported at
   the start of the module. *)
let file_options e ~library file =
  let leading =
    match Parse.header file with
    | Some _ -> Parse.preamble file
    | None -> Parse.declarations file
  in
  let library_flags =
    match (library : Session.library) with
    | Session.No_library -> false
    | Session.Library_error message -> Session.fail e 0 message
    | Session.Library { file; flags } ->
        (match Options.apply e.Session.options flags with
        | Ok (options, warnings) ->
            List.iter
              (fun (warning, message) -> Session.warn e 0 warning message)
              warnings;
            e.options <- options
        | Error message ->
            Session.fail e 0 ("[OptionError] " ^ file ^ ": " ^ message));
        Option.iter (Session.fail e 0) (Options.unsafe e.options);
        flags <> []
  in
  let rec apply last = function
    | { Parse.decl = Parse.Pragma; token } :: rest -> (
        match pragma_words (pragma_body e token) with
        | "OPTIONS" :: words ->
            (* [--html-syntax] is Ag2O's own: the lexer has already read it
               and turned on markup, and it changes nothing else. It is
               only an option of a file's leading pragmas; a library file
               or a later pragma that names it gets Agda's treatment. *)
            let words =
              List.filter (fun word -> word <> "--html-syntax") words
            in
            (match Options.apply e.options words with
            | Ok (options, warnings) ->
                List.iter
                  (fun (warning, message) ->
                    Session.warn e token warning message)
                  warnings;
                e.options <- options
            | Error message -> Session.fail e token ("[OptionError] " ^ message));
            e.leading_options <- token :: e.leading_options;
            Option.iter (Session.fail e token) (Options.unsafe e.options);
            apply (Some token) rest
        | _ -> apply last rest)
    | _ -> last
  in
  (match apply None leading with
  | Some token -> refuse_unsupported e token
  | None -> if library_flags then refuse_unsupported e 0);
  Option.iter
    (fun (warning, token) ->
      Session.unsupported e token
        ("--warning=error, as agx does not decide the warning "
       ^ Warnings.name warning))
    (Warning_triggers.refusal ~declarations:(Parse.declarations file) e.options
       e.tokens)

(* Pragmas that --safe forbids outside Agda's builtin modules, with Agda's
   errors. *)
let unsafe_pragma = function
  | "COMPILE" ->
      Some "[PragmaCompiled] COMPILE pragma not allowed in safe mode."
  | ( "ETA" | "INJECTIVE" | "NON_COVERING" | "NO_POSITIVITY_CHECK"
    | "NO_UNIVERSE_CHECK" | "NON_TERMINATING" | "POLARITY" | "TERMINATING" ) as
    word ->
      let warning =
        match word with
        | "ETA" -> "SafeFlagEta"
        | "INJECTIVE" -> "SafeFlagInjective"
        | "NON_COVERING" -> "SafeFlagNoCoverageCheck"
        | "NO_POSITIVITY_CHECK" -> "SafeFlagNoPositivityCheck"
        | "NO_UNIVERSE_CHECK" -> "SafeFlagNoUniverseCheck"
        | "NON_TERMINATING" -> "SafeFlagNonTerminating"
        | "POLARITY" -> "SafeFlagPolarity"
        | _ -> "SafeFlagTerminating"
      in
      Some ("[" ^ warning ^ "] Cannot use " ^ word ^ " pragma with safe flag.")
  | _ -> None

let rec pragma_token tokens index =
  if Lex.is_trivia (Lex.kind tokens index) then pragma_token tokens (index + 1)
  else index

let warning_message e token kind tokens message =
  if
    Lex.has_errors tokens
    || Lex.kind tokens message <> Lex.String
    || Lex.kind tokens (pragma_token tokens (message + 1)) <> Lex.End
  then Session.fail e token (kind ^ " expects one string literal");
  match Lex.literal tokens message with
  | Ok (Lex.Text message) -> message
  | Ok (Lex.Scalar _) -> Session.fail e token (kind ^ " expects a string")
  | Error message -> Session.fail e token (kind ^ ": " ^ message)

let import_warning e token body =
  let tokens = Lex.scan (Source.of_string body) in
  let message = pragma_token tokens (pragma_token tokens 0 + 1) in
  Interface.warn_on_import e.Session.session.view
    (warning_message e token "WARNING_ON_IMPORT" tokens message)

let pragma_name e token kind tokens =
  let rec name path index =
    if Lex.kind tokens index <> Lex.Name then
      Session.fail e token (kind ^ " expects a name");
    let component = Lex.text tokens index in
    let next = pragma_token tokens (index + 1) in
    if Lex.kind tokens next = Lex.Dot then
      name (component :: path) (pragma_token tokens (next + 1))
    else (List.rev path, component, next)
  in
  name [] (pragma_token tokens (pragma_token tokens 0 + 1))

let usage_warning e ctx token body =
  let tokens = Lex.scan (Source.of_string body) in
  let path, name, message = pragma_name e token "WARNING_ON_USAGE" tokens in
  let message = warning_message e token "WARNING_ON_USAGE" tokens message in
  Interface.note_usage_warning e.Session.session.view;
  if path = [] && Context.lookup ctx name >= 0 then
    Session.warn e token UselessPragma ("Not a defined name: " ^ name)
  else
    let entry =
      Option.bind (Scope.find_module e.scope path) (fun scope ->
          Scope.find scope name)
    in
    let rec attach = function
      | Session.Global { id; _ } ->
          Interface.warn_on_usage e.session.view id message
      | Session.Constructors uses ->
          List.iter
            (fun { Session.constructor; _ } ->
              Interface.warn_on_usage e.session.view constructor message)
            uses
      | Session.Synonym candidates ->
          List.iter
            (fun synonym ->
              Interface.warn_on_usage e.session.view
                synonym.Session.synonym_warning_id message)
            candidates
      | Session.Ambiguous fields
        when Option.is_some
               (Session.field_candidates e (Session.Ambiguous fields)) ->
          List.iter attach fields
      | _ -> ()
    in
    match entry with
    | Some entry -> attach entry.entity
    | None ->
        Session.warn e token NotInScope
          ("Not in scope: " ^ String.concat "." (path @ [ name ]))

let injective_for_inference e ctx token body =
  let tokens = Lex.scan (Source.of_string body) in
  let path, name, last = pragma_name e token "INJECTIVE_FOR_INFERENCE" tokens in
  if Lex.has_errors tokens || Lex.kind tokens last <> Lex.End then
    Session.fail e token "INJECTIVE_FOR_INFERENCE expects one name";
  let expects () =
    Session.warn e token PragmaExpectsDefinedSymbol
      "Target of INJECTIVE_FOR_INFERENCE pragma should be a defined symbol"
  in
  if path = [] && Context.lookup ctx name >= 0 then expects ()
  else
    let entry =
      Option.bind (Scope.find_module e.Session.scope path) (fun scope ->
          if scope.ambiguous then Session.fail e token "ambiguous module name";
          Scope.find scope name)
    in
    match entry with
    | Some { entity = Session.Global { id; _ }; _ }
      when Option.is_some (Session.projection_site e id) ->
        expects ()
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Term.global e.core id).Term.definition with
        | Term.Function { Term.builtin = None; _ } ->
            Interface.mark_for_inference e.core ~loaded:e.session.loaded
              e.session.view id;
            Session.update_call_inference e
        | _ ->
            Session.warn e token UselessPragma
              "INJECTIVE_FOR_INFERENCE directive only applies to functions")
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
        expects ()
    | Some _ ->
        Session.unsupported e token ("INJECTIVE_FOR_INFERENCE for " ^ name)
    | None ->
        Session.warn e token NotInScope
          ("Not in scope: " ^ String.concat "." (path @ [ name ]))

(* Agda's [NOT_PROJECTION_LIKE]: the function is never made projection-like,
   nor is a copy that applying a module makes of it. Also clear eligibility
   when the pragma follows an already checked definition. *)
let not_projection_like e ctx token name =
  let expects () =
    Session.warn e token PragmaExpectsUnambiguousProjectionOrFunction
      "Target of NOT_PROJECTION_LIKE pragma should be a function or projection"
  in
  if (not (String.contains name '.')) && Context.lookup ctx name >= 0 then
    expects ()
  else
    match Scope.find e.Session.scope name with
    | None when not (String.contains name '.') ->
        Session.warn e token NotInScope ("Not in scope: " ^ name)
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Term.global e.core id).Term.definition with
        | Term.Function _ when Session.Ids.mem e.session.fields id ->
            Session.unsupported e token
              "NOT_PROJECTION_LIKE for a record projection"
        | Term.Function _ ->
            Session.Ids.replace e.session.not_projection_like id ();
            (Term.global e.core id).Term.projection_status <- Term.No_projection
        | _ ->
            Session.warn e token UselessPragma
              "NOT_PROJECTION_LIKE directive only applies to functions")
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
        expects ()
    | _ -> Session.unsupported e token ("NOT_PROJECTION_LIKE for " ^ name)

let is_catchall e token = pragma_words (pragma_body e token) = [ "CATCHALL" ]

let non_terminating_signature e =
  (not (Options.safe e.Session.options))
  && e.pending = [] && e.nesting = 0 && e.group = []
  && e.sealing = Session.Transparent
  && (not e.shadowing) && e.instance_block = None

let invalid_catchall e token =
  Session.warn e token InvalidCatchallPragma
    "The CATCHALL pragma can only precede a function clause."

let mark_constructor e word id ~eta =
  let session = e.Session.session in
  let marked = session.inline_constructors in
  if Session.Ids.find_opt marked id = Some true then
    session.non_eta_inlines <- session.non_eta_inlines - 1;
  if word = "INLINE" then (
    Session.Ids.replace marked id (not eta);
    if not eta then session.non_eta_inlines <- session.non_eta_inlines + 1)
  else Session.Ids.remove marked id

(* The keyword [constructor] in a record namespace resolves to the
   constructor itself, even when the record gives it no unqualified name. *)
let inline_record e token word owner =
  let scope = Scope.find_module e.Session.scope [ owner ] in
  if Option.fold ~none:false ~some:(fun scope -> scope.Scope.ambiguous) scope
  then Session.unsupported e token "an ambiguous inline record module";
  match Option.bind scope (fun scope -> Scope.find scope "constructor") with
  | Some { entity = Session.Constructors [ { constructor; fixed = None } ]; _ }
    -> (
      let data = (Session.constructor_of e constructor).Term.datatype in
      if Session.Ids.mem e.session.coinductive data then
        Session.unsupported e token "INLINE on a coinductive constructor";
      match Session.datatype_of e data with
      | Some info when info.Term.record && info.defined ->
          if info.eta || Session.Ids.mem e.session.unmatchable data then
            mark_constructor e word constructor ~eta:info.eta
          else
            Session.warn e token UselessPragma
              (word
             ^ " directive only works on functions or constructors of records \
                that allow copattern matching")
      | _ -> Session.unsupported e token "an unresolved record constructor")
  | None ->
      Session.fail e token
        ("[NotInScope] Not in scope: " ^ owner ^ ".constructor")
  | Some _ ->
      Session.unsupported e token "an ambiguous inline record constructor"

(* A common display form drops the explicit record argument and prints
   the instance-opened copy, e.g. [R._+_ _ x y = x + y]. The copy must
   have a different identity: an ordinary open would be recursive.
   Require a local original as the head and a distinct copy on the RHS,
   so the copy cannot itself be the head of another accepted form. *)
let field_display e body head =
  let exception Other in
  let require condition = if not condition then raise Other in
  let global scope name =
    match Scope.find scope name with
    | Some { entity = Session.Global { id; _ }; _ } -> id
    | _ -> raise Other
  in
  try
    let owner, field =
      match String.split_on_char '.' head with
      | [ owner; field ] -> (owner, field)
      | _ -> raise Other
    in
    let scope =
      match Scope.find_module e.Session.scope [ owner ] with
      | Some scope when not scope.ambiguous -> scope
      | _ -> raise Other
    in
    let member = global scope field and copy = global e.scope field in
    let original = Term.global e.core member in
    require (copy <> member && Session.copied_from e.session member < 0);
    require (String.equal original.name (Session.qualified e head));
    (match Session.Ids.find_opt e.session.field_origins copy with
    | Some (origin, _) ->
        require (origin = member && Session.Ids.mem e.session.fields member)
    | None -> (
        (* Instance opening also forwards record methods. Check the
           recorded origin and the unapplied body, since an ordinary
           module application can supply other arguments. *)
        require (Session.copied_from e.session copy = member);
        require
          (Option.is_some (Session.record_origin e (global e.scope owner)));
        match (original.definition, (Term.global e.core copy).definition) with
        | ( Term.Function { tree = Some _; _ },
            Term.Function { tree = Some (Term.Body (Term.Def id)); _ } ) ->
            require (id = member)
        | _ -> raise Other));
    let tokens = Lex.scan (Source.of_string body) in
    require (not (Lex.has_errors tokens));
    let index = ref (pragma_token tokens 0) in
    let kind () = Lex.kind tokens !index in
    let take expected =
      require (kind () = expected);
      let text = Lex.text tokens !index in
      index := pragma_token tokens (!index + 1);
      text
    in
    require (take Lex.Name = "DISPLAY");
    require (take Lex.Name = owner);
    ignore (take Lex.Dot);
    require (take Lex.Name = field);
    ignore (take Lex.Underscore);
    let rec names limit acc =
      if kind () <> Lex.Name then List.rev acc
      else (
        require (limit > 0);
        names (limit - 1) (take Lex.Name :: acc))
    in
    let variables = names 8 [] in
    ignore (take Lex.Equals);
    let rhs = names 17 [] in
    require (kind () = Lex.End && rhs <> []);
    require
      (List.length (List.sort_uniq String.compare variables)
      = List.length variables);
    List.iter
      (fun name ->
        require
          ((not (String.contains name '_'))
          && Scope.find e.scope name = None
          && Scope.notations e.scope name = []))
      variables;
    let classify name =
      match Scope.notations e.scope name with
      | [] -> Mixfix.Atom name
      | parts ->
          require (Scope.find e.scope name = None);
          Mixfix.Part (name, name, parts)
    in
    match Mixfix.resolve (Array.of_list (List.map classify rhs)) with
    | Ok (Mixfix.Leaf name) -> variables = [] && String.equal field name
    | Ok
        (Mixfix.Apply (Mixfix.Leaf name, args) | Mixfix.Operator (name, _, args))
      ->
        String.equal name field
        && args = List.map (fun name -> Mixfix.Leaf name) variables
    | _ -> false
  with
  | Other -> false
  | Mixfix.Resource_exhausted -> raise (Term.Resource_exhausted Term.Steps)

(* [DISPLAY D _ x = f x] can print a datatype application or an applied
   definition through a local function. For function heads only allow
   earlier targets. Together with the function-only target restriction
   that makes every accepted display chain acyclic. For [Not A = ¬ A]
   also check that [Not] forwards directly to the unique prefix [¬_]. *)
let application_display ~prefix e head variable target =
  let bare name =
    (not (String.contains name '_'))
    &&
    let tokens = Lex.scan (Source.of_string name) in
    (not (Lex.has_errors tokens))
    && Lex.kind tokens 0 = Lex.Name
    && Lex.kind tokens 1 = Lex.End
    && String.equal (Lex.text tokens 0) name
  in
  let lookup name =
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Global { id; _ }; _ } -> Some id
    | _ -> None
  in
  bare head && bare variable && bare target
  && Scope.find e.scope variable = None
  && Scope.notations e.scope variable = []
  &&
  let name = if prefix then target ^ "_" else target in
  ((not prefix)
  || Scope.find e.scope target = None
     &&
     match Scope.notations e.scope target with
     | [ notation ] -> String.equal notation.Mixfix.name name
     | _ -> false)
  &&
  match (lookup head, lookup name) with
  | Some source, Some dest -> (
      let global = Term.global e.core dest in
      String.equal global.Term.name (Session.qualified e name)
      && (match global.definition with
         | Term.Function { tree = Some _; _ } -> true
         | _ -> false)
      &&
      match (Term.global e.core source).definition with
      | Term.Datatype { defined = true; _ } -> not prefix
      | Term.Function { tree = Some (Term.Body (Term.Def id)); _ } when prefix
        ->
          dest < source && id = dest
      | Term.Function { tree = Some _; _ } -> (not prefix) && dest < source
      | _ -> false)
  | _ -> false

let pragma e (ctx : Context.t) token =
  let body = pragma_body e token in
  let words = pragma_words body in
  (match words with
  | word :: _ when Options.safe e.Session.options && not (builtin_module e) ->
      Option.iter (Session.fail e token) (unsafe_pragma word)
  | _ -> ());
  match words with
  | [ "CATCHALL" ] -> invalid_catchall e token
  (* The file's leading OPTIONS pragmas are already applied. Agda ignores the
     others with a benign warning. *)
  | "OPTIONS" :: _ ->
      if not (List.mem token e.leading_options) then
        Session.warn e token UselessPragma
          "OPTIONS pragma only allowed at beginning of file, before top module \
           declaration"
  | [ "BUILTIN"; ("CHAR" | "STRING" | "WORD64" | "REWRITE"); _ ]
    when ctx.level <> 0 ->
      Session.fail e token
        "The BUILTIN pragma cannot appear inside a bound context"
  (* Agda resolves the pragma argument, but the enclosing datatype
     already owns the binding. Never replace it with this name. *)
  | [ "BUILTIN"; (("REFL" | "ZERO" | "SUC" | "NIL" | "CONS") as old); name ] ->
      if ctx.level <> 0 then
        Session.unsupported e token "a legacy builtin in a bound context";
      (match Scope.find e.scope name with
      | Some { entity = Session.Global _ | Session.Constructors (_ :: _); _ } ->
          ()
      | Some _ -> Session.unsupported e token "a legacy builtin on an alias"
      | None -> Session.fail e token ("not in scope: " ^ name));
      let owner =
        match old with
        | "REFL" -> "EQUALITY"
        | "ZERO" | "SUC" -> "NATURAL"
        | _ -> "LIST"
      in
      Session.warn e token OldBuiltin
        ("Builtin " ^ old ^ " no longer exists. It is now bound by BUILTIN "
       ^ owner)
  | [ "BUILTIN"; "REWRITE"; name ] -> Rewriting.bind_relation e token name
  | [ "BUILTIN"; builtin; name ] -> bind_builtin e token builtin name
  | "POLARITY" :: _ ->
      (* The block's pragmas were read before its declarations, and a
         postulate reads its polarities when it is declared. *)
      ()
  | "REWRITE" :: names -> Rewriting.add_rules e ctx token names
  | [ (("INLINE" | "NOINLINE") as word); name ]
    when not (String.contains name '.') -> (
      (* Inlining changes which calls termination and positivity inspect.
         Ordinary reduction keeps the same definition. *)
      match Scope.find e.scope name with
      | None -> Session.warn e token NotInScope ("Not in scope: " ^ name)
      | Some { entity = Session.Global { id; _ }; _ } -> (
          match (Term.global e.core id).Term.definition with
          | Term.Function _ ->
              if word = "INLINE" then Session.Ids.replace e.session.inline id ()
              else Session.Ids.remove e.session.inline id
          | _ ->
              Session.warn e token UselessPragma
                (word
               ^ " directive only works on functions or constructors of \
                  records that allow copattern matching"))
      | Some
          {
            entity = Session.Constructors [ { Session.constructor = id; _ } ];
            _;
          }
        when match (Term.global e.core id).Term.definition with
             | Term.Constructor { Term.datatype; _ } ->
                 Session.Ids.mem e.session.coinductive datatype
             | _ -> false ->
          (* Agda turns a clause that returns such a constructor into
             copattern clauses, which can make a call guarded. *)
          Session.unsupported e token "INLINE on a coinductive constructor"
      | Some
          { entity = Session.Constructors [ { constructor; fixed = None } ]; _ }
        when Context.lookup ctx name < 0
             &&
             match
               Session.datatype_of e
                 (Session.constructor_of e constructor).datatype
             with
             | Some { record = true; defined = true; eta = true; _ } -> true
             | _ -> false ->
          mark_constructor e word constructor ~eta:true
      (* Agda decides by the kind of constructor or name. *)
      | Some _ ->
          Session.undecided e token UselessPragma;
          if word = "INLINE" then Session.undecided e token InlineNoExactSplit)
  | [ (("INLINE" | "NOINLINE") as word); name ]
    when String.ends_with ~suffix:".constructor" name -> (
      match String.split_on_char '.' name with
      | [ owner; "constructor" ] when owner <> "" ->
          inline_record e token word owner
      | _ -> Session.unsupported e token "a nested inline constructor path")
  | [ "ETA"; name ] -> (
      (* Upstream's [EtaPragma]: eta for a coinductive record is unsafe,
         as expanding a value of it need not stop, and matching on the
         record stays forbidden. Any other target only warns. *)
      let useless message = Session.warn e token UselessPragma message in
      let no_record () =
        useless "ETA pragma is only applicable to coinductive records"
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when Session.Ids.mem e.session.coinductive id
             && Session.builtin e "INFINITY" <> Some id -> (
          match Session.datatype_of e id with
          | Some _ when Session.Ids.mem e.session.eta_refused id ->
              useless "ETA pragma conflicts with no-eta-equality declaration"
          | Some info -> info.Term.eta <- true
          | None -> no_record ())
      | Some { entity = Session.Global _; _ } -> no_record ()
      | Some { entity = Session.Constructors _; _ } ->
          Session.warn e token PragmaExpectsDefinedSymbol
            "Target of ETA pragma should be a defined symbol"
      | Some _ ->
          Session.undecided e token UselessPragma;
          Session.undecided e token PragmaExpectsDefinedSymbol
      | None -> Session.warn e token NotInScope ("Not in scope: " ^ name))
  | "INJECTIVE_FOR_INFERENCE" :: _ -> injective_for_inference e ctx token body
  | [ "NOT_PROJECTION_LIKE"; name ] -> not_projection_like e ctx token name
  | "WARNING_ON_IMPORT" :: _ -> import_warning e token body
  | "WARNING_ON_USAGE" :: _ -> usage_warning e ctx token body
  | "DISPLAY" :: head :: "_" :: _
    when ctx.level = 0
         && Warnings.as_errors (Options.warning_mode e.options)
         && field_display e body head ->
      ()
  | [ "DISPLAY"; head; "_"; variable; "="; target; argument ]
    when ctx.level = 0
         && Warnings.as_errors (Options.warning_mode e.options)
         && String.equal variable argument
         && application_display ~prefix:false e head variable target ->
      ()
  | [ "DISPLAY"; head; variable; "="; target; argument ]
    when ctx.level = 0
         && Warnings.as_errors (Options.warning_mode e.options)
         && String.equal variable argument
         && application_display ~prefix:true e head variable target ->
      ()
  | "DISPLAY" :: head :: _ ->
      (* Agda scope checks the head of a display form's left-hand side; the
         rest of the form, which agx ignores, can raise other warnings. *)
      if
        head.[0] <> '('
        && (not (String.contains head '.'))
        && Scope.find e.scope head = None
      then Session.warn e token NotInScope ("Not in scope: " ^ head)
      else (
        Session.undecided e token UselessPragma;
        Session.undecided e token InvalidDisplayForm;
        Session.undecided e token UnusedVariablesInDisplayForm)
  | (("INLINE" | "NOINLINE" | "STATIC" | "COMPILE") as word) :: _ ->
      if word = "INLINE" then Session.undecided e token InlineNoExactSplit;
      (* Agda resolves the name, which may not be in scope or not name a
         definition of the right kind. *)
      List.iter
        (Session.undecided e token)
        [
          NotInScope;
          UselessPragma;
          PragmaExpectsUnambiguousProjectionOrFunction;
          PragmaCompileWrongName;
        ]
  | ("FOREIGN" | "DISPLAY") :: _ -> ()
  | (("OVERLAPPABLE" | "OVERLAPPING" | "OVERLAPS" | "INCOHERENT") as word)
    :: names ->
      let mode : Session.overlap =
        match word with
        | "OVERLAPPABLE" -> Session.Overlappable
        | "OVERLAPPING" -> Session.Overlapping
        | "OVERLAPS" -> Session.Overlaps
        | _ -> Session.Incoherent
      in
      List.iter
        (fun name ->
          match Scope.find e.scope name with
          | Some { entity = Session.Global { id; _ }; _ } ->
              (* Agda only warns about a pragma for a definition of another
                 module or for one that is no instance, and ignores it. *)
              let own =
                e.qualifier = ""
                || String.starts_with ~prefix:(e.qualifier ^ ".")
                     (Term.global e.core id).Term.name
              in
              if own && Instances.is_instance e id then
                if Session.Ids.mem e.session.overlap id then
                  Session.fail e token ("duplicate overlap pragma for " ^ name)
                else Session.Ids.replace e.session.overlap id mode
              else Session.undecided e token UselessPragma
          | Some { entity = Session.Constructors _; _ } ->
              Session.warn e token UselessPragma
                (word ^ " pragma can only be applied to instances")
          | Some _ -> Session.undecided e token UselessPragma
          | None -> Session.warn e token NotInScope ("Not in scope: " ^ name))
        names
  | word :: _ -> Session.unsupported e token ("pragma " ^ word)
  | [] -> Session.fail e token "empty pragma"
