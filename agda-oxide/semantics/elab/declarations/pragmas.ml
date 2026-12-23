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

let reflection_operations = Reflection_builtins.operations
let bind_kan = Equivalence_builtins.bind_kan
let kan_type = Cubical_signatures.kan_type
let primitive = Intrinsic_bindings.primitive
let complete_composition = Interval_primitives.complete_composition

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
    (Warning_triggers.refusal ~declarations:(Parse.declarations file)
       ~relevance_attributes:(Parse.relevance_attributes file)
       e.options e.tokens)

let removed_termination_pragma =
  "Pragma {-# NO_TERMINATION_CHECK #-} has been removed. To skip the \
   termination check, label your definitions either as {-# TERMINATING #-} or \
   {-# NON_TERMINATING #-}."

(* Pragmas that --safe forbids outside Agda's builtin modules, with Agda's
   errors. *)
let unsafe_pragma = function
  | "NO_TERMINATION_CHECK" ->
      Some ("[PragmaNoTerminationCheck] " ^ removed_termination_pragma)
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

let pragma_token = Display_forms.pragma_token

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

(* Include qualified uses, pragma bodies and renaming sources. Looking
   through trivia is conservative, since a match keeps the refusal. *)
let mentions (e : Session.state) name =
  let source = Lex.source e.tokens in
  let bytes = Source.bytes source in
  let length = String.length name and limit = String.length bytes in
  (* Charge the eight-byte scan and each bounded slice comparison. *)
  Term.charge e.core ((limit + 7) lsr 3);
  let rec search start =
    let i = Scan.swar bytes name.[0] ~start ~length:(limit - start) in
    i < limit
    &&
    (Term.tick e.core;
     Source.equal_slice source ~start:i (Source.of_string name) ~other_start:0
       ~length
     || search (i + 1))
  in
  search 0

(* Whether any of several names occurs, in one pass over the source.
   Charge that pass once and each comparison at a matching first byte.
   Without a match this saves one scan charge per further name. *)
let mentions_any (e : Session.state) = function
  | [] -> false
  | [ name ] -> mentions e name
  | names when List.exists (fun name -> String.length name = 0) names ->
      List.exists (mentions e) names
  | names ->
      let source = Lex.source e.tokens in
      let bytes = Source.bytes source in
      let limit = String.length bytes in
      let starts = Array.make 256 [] in
      List.iter
        (fun name ->
          let first = Char.code name.[0] in
          starts.(first) <- Source.of_string name :: starts.(first))
        names;
      Term.charge e.core ((limit + 7) lsr 3);
      let rec search start =
        start < limit
        && (List.exists
              (fun name ->
                Term.tick e.core;
                Source.equal_slice source ~start name ~other_start:0
                  ~length:(Source.length name))
              starts.(Char.code bytes.[start])
           || search (start + 1))
      in
      search 0

let possible_usage_warning e = function
  | Interface.No_usage -> false
  | Undecided -> true
  | Ordinary names -> mentions_any e names

(* All local warning pragmas share the same source. Inspect it just
   once, including notation and renamings following the final pragma. *)
let finish_usage_warnings (e : Session.state) =
  let view = e.session.view in
  if
    Interface.has_local_spellings view
    && (mentions e "syntax" || mentions e "renaming")
  then Interface.note_usage_warning view None

let warning_spelling (e : Session.state) name
    (entry : Session.entity Scope.entry) =
  match entry.entity with
  | Session.Global { id; prefix = 0; parameters = 0; reexported = false }
    when e.file_scope && e.nesting = 0
         && String.length name > 0
         && String.length name <= 64
         && String.for_all
              (function
                | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' -> true | _ -> false)
              name -> (
      let global = Term.global e.core id in
      match global.definition with
      | (Term.Axiom | Term.Function _)
        when String.equal global.name (Session.qualified e name) ->
          Some name
      | _ -> None)
  | _ -> None

let usage_warning e ctx token body =
  let tokens = Lex.scan (Source.of_string body) in
  let path, name, message = pragma_name e token "WARNING_ON_USAGE" tokens in
  let message = warning_message e token "WARNING_ON_USAGE" tokens message in
  if path = [] && Context.lookup ctx name >= 0 then (
    Interface.note_usage_warning e.Session.session.view None;
    Session.warn e token UselessPragma ("Not a defined name: " ^ name))
  else
    let entry =
      Option.bind (Scope.find_module e.scope path) (fun scope ->
          Scope.find scope name)
    in
    let spelling =
      if path = [] && ctx.level = 0 then
        Option.bind entry (warning_spelling e name)
      else None
    in
    Interface.note_usage_warning e.session.view spelling;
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

let non_terminating_signature e token words =
  (not (Options.safe e.Session.options))
  && e.pending = [] && e.nesting = 0 && e.group = []
  && e.sealing = Session.Transparent
  && (not e.shadowing) && e.instance_block = None
  &&
  match words with
  | [ "NON_TERMINATING" ] -> true
  | [ "NO_TERMINATION_CHECK" ] ->
      (* Agda's nicePragma treats this as NON_TERMINATING, never as TERMINATING. *)
      Session.warn e token PragmaNoTerminationCheck removed_termination_pragma;
      true
  | _ -> false

let seal_non_terminating e token names =
  if List.map snd e.Session.pending <> names then
    Session.unsupported e token "NON_TERMINATING in a mutual group";
  List.iter
    (fun (id, _) ->
      Session.withhold e id
        {
          Session.owner = Session.Non_terminating;
          withheld = None;
          eta = false;
        })
    e.pending

(* A TERMINATING pragma outside --safe, which reports it instead. *)
let terminating_allowed e = not (Options.safe e.Session.options)

let invalid_catchall e token =
  Session.warn e token InvalidCatchallPragma
    "The CATCHALL pragma can only precede a function clause."

let mark_constructor e word id ~eta =
  let session = e.Session.session in
  let mode =
    if word = "NOINLINE" then Interface.Not_inline
    else if eta then Interface.Inline_eta
    else Interface.Inline_non_eta
  in
  Interface.mark_constructor e.core ~loaded:session.loaded session.view id mode

let useless_inline e token word =
  Session.warn e token UselessPragma
    (word
   ^ " directive only works on functions or constructors of records that allow \
      copattern matching")

(* The direct name and the record's [constructor] alias must mark the
   same constructor, including when NOINLINE cancels a previous mark. *)
let inline_constructor e token word constructor =
  let data = (Session.constructor_of e constructor).Term.datatype in
  if Session.Ids.mem e.Session.session.coinductive data then
    Session.unsupported e token "INLINE on a coinductive constructor";
  match Session.datatype_of e data with
  | Some info when info.Term.defined ->
      if info.record && (info.eta || Session.Ids.mem e.session.unmatchable data)
      then mark_constructor e word constructor ~eta:info.eta
      else useless_inline e token word
  | _ -> Session.unsupported e token "an unresolved record constructor"

(* The keyword [constructor] in a record namespace resolves to the
   constructor itself, even when the record gives it no unqualified name. *)
let inline_record e token word owner =
  let scope = Scope.find_module e.Session.scope [ owner ] in
  if Option.fold ~none:false ~some:(fun scope -> scope.Scope.ambiguous) scope
  then Session.unsupported e token "an ambiguous inline record module";
  match Option.bind scope (fun scope -> Scope.find scope "constructor") with
  | Some { entity = Session.Constructors [ { constructor; fixed = None } ]; _ }
    ->
      inline_constructor e token word constructor
  | None ->
      Session.fail e token
        ("[NotInScope] Not in scope: " ^ owner ^ ".constructor")
  | Some _ ->
      Session.unsupported e token "an ambiguous inline record constructor"

let pragma e (ctx : Context.t) token =
  let body = pragma_body e token in
  let words = pragma_words body in
  (match words with
  | word :: _
    when Options.safe e.Session.options
         && not (Builtin_request.in_embedded_module e) ->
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
  | [ "BUILTIN"; builtin; name ] ->
      Builtin_bindings.bind_builtin e token builtin name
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
          | _ -> useless_inline e token word)
      | Some
          { entity = Session.Constructors [ { constructor; fixed = None } ]; _ }
        when Context.lookup ctx name < 0 ->
          inline_constructor e token word constructor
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
  | "DISPLAY" :: _
    when ctx.level = 0
         && Warnings.as_errors (Options.warning_mode e.options)
         && Display_forms.checked e body words ->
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
  | "COMPILE" :: "GHC" :: name :: "=" :: code :: _
    when code <> "type" && code <> "data" -> (
      (* The GHC backend permits value definitions for postulates.
         Foreign code is opaque to the type checker. *)
      match Scope.find e.scope name with
      | Some
          {
            entity =
              Session.Global
                { id; prefix = 0; parameters = 0; reexported = false };
            _;
          }
        when ctx.level = 0 && e.file_scope && e.nesting = 0
             && (not (String.contains name '.'))
             && String.equal (Session.qualified e name)
                  (Term.global e.core id).name
             && (Term.global e.core id).definition = Term.Axiom
             && not
                  (Session.Ids.mem e.session.erased id
                  || Session.Ids.mem e.session.irrelevant id) ->
          ()
      | None when ctx.level = 0 && not (String.contains name '.') ->
          Session.warn e token NotInScope ("Not in scope: " ^ name)
      | _ ->
          List.iter
            (Session.undecided e token)
            [
              PragmaCompileErased;
              PragmaCompileList;
              PragmaCompileMaybe;
              PragmaCompileUnparsable;
              PragmaCompileWrong;
              NotInScope;
              UselessPragma;
              PragmaExpectsUnambiguousProjectionOrFunction;
              PragmaCompileWrongName;
            ])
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
      let mode id : Session.overlap =
        match word with
        | "OVERLAPPABLE" -> Session.Overlappable
        | "OVERLAPPING" -> Session.Overlapping
        | "OVERLAPS" -> Session.Overlaps
        | _ ->
            let binders =
              Option.value ~default:0
                (Session.Instance_positions.find_opt id e.instance_positions)
            in
            Session.Incoherent
              (Interface.local_ordinal e.core e.session.view id + binders)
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
                else Session.Ids.replace e.session.overlap id (mode id)
              else Session.undecided e token UselessPragma
          | Some { entity = Session.Constructors _; _ } ->
              Session.warn e token UselessPragma
                (word ^ " pragma can only be applied to instances")
          | Some _ -> Session.undecided e token UselessPragma
          | None -> Session.warn e token NotInScope ("Not in scope: " ^ name))
        names
  | word :: _ -> Session.unsupported e token ("pragma " ^ word)
  | [] -> Session.fail e token "empty pragma"
