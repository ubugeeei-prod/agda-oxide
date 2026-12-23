let pragma_body, pragma_words = Pragma_text.(body, words)
let file_options = File_options.apply

let possible_usage_warning, finish_usage_warnings =
  Usage_warnings.(possible, finish)

let reflection_operations = Reflection_builtins.operations
let bind_kan = Equivalence_builtins.bind_kan
let kan_type = Cubical_signatures.kan_type
let primitive = Intrinsic_bindings.primitive
let complete_composition = Interval_primitives.complete_composition
let not_in_scope = Pragma_text.not_in_scope

(* Pragmas that mark the clauses or signatures after them. *)

let is_catchall e token = pragma_words (pragma_body e token) = [ "CATCHALL" ]

let invalid_catchall e token =
  Session.warn e token InvalidCatchallPragma
    "The CATCHALL pragma can only precede a function clause."

(* A TERMINATING pragma outside --safe, which reports it instead. *)
let terminating_allowed e = not (Options.safe e.Session.options)

let removed_termination_pragma =
  "Pragma {-# NO_TERMINATION_CHECK #-} has been removed. To skip the \
   termination check, label your definitions either as {-# TERMINATING #-} or \
   {-# NON_TERMINATING #-}."

(* Pragmas that --safe forbids outside Agda's builtin modules, with Agda's
   errors. *)
let forbidden_when_safe = function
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

(* An OPTIONS pragma after the declarations have begun. The file's leading ones
   are already applied. Agda ignores the others with a benign warning. *)
let late_options (e : Session.state) token =
  if not (List.mem token e.leading_options) then
    Session.warn e token UselessPragma
      "OPTIONS pragma only allowed at beginning of file, before top module \
       declaration"

(* Agda resolves the pragma argument, but the enclosing datatype
   already owns the binding. Never replace it with this name. *)
let old_builtin (e : Session.state) (ctx : Session.ctx) token builtin name
    ~owner =
  if ctx.level <> 0 then
    Session.unsupported e token "a legacy builtin in a bound context";
  (match Scope.find e.scope name with
  | Some { entity = Session.Global _ | Session.Constructors (_ :: _); _ } -> ()
  | Some _ -> Session.unsupported e token "a legacy builtin on an alias"
  | None -> Session.fail e token ("not in scope: " ^ name));
  Session.warn e token OldBuiltin
    ("Builtin " ^ builtin ^ " no longer exists. It is now bound by BUILTIN "
   ^ owner)

let builtin e (ctx : Session.ctx) token builtin name =
  match builtin with
  | ("CHAR" | "STRING" | "WORD64" | "REWRITE") when ctx.level <> 0 ->
      Session.fail e token
        "The BUILTIN pragma cannot appear inside a bound context"
  | "REFL" -> old_builtin e ctx token builtin name ~owner:"EQUALITY"
  | "ZERO" | "SUC" -> old_builtin e ctx token builtin name ~owner:"NATURAL"
  | "NIL" | "CONS" -> old_builtin e ctx token builtin name ~owner:"LIST"
  | "REWRITE" -> Rewriting.bind_relation e token name
  | _ -> Builtin_bindings.bind_builtin e token builtin name

(* Upstream's [EtaPragma]: eta for a coinductive record is unsafe,
   as expanding a value of it need not stop, and matching on the
   record stays forbidden. Any other target only warns. *)
let eta (e : Session.state) token name =
  let useless message = Session.warn e token UselessPragma message in
  let is_coinductive id =
    Session.Ids.mem e.session.coinductive id
    && Session.builtin e "INFINITY" <> Some id
  in
  let record id =
    if is_coinductive id then Session.datatype_of e id else None
  in
  match Scope.find e.scope name with
  | Some { entity = Session.Global { id; _ }; _ } -> (
      match record id with
      | None -> useless "ETA pragma is only applicable to coinductive records"
      | Some _ when Session.Ids.mem e.session.eta_refused id ->
          useless "ETA pragma conflicts with no-eta-equality declaration"
      | Some info -> info.eta <- true)
  | Some { entity = Session.Constructors _; _ } ->
      Session.warn e token PragmaExpectsDefinedSymbol
        "Target of ETA pragma should be a defined symbol"
  | Some _ ->
      Session.undecided e token UselessPragma;
      Session.undecided e token PragmaExpectsDefinedSymbol
  | None -> not_in_scope e token name

let injective_for_inference (e : Session.state) ctx token body =
  let kind = "INJECTIVE_FOR_INFERENCE" in
  let tokens = Pragma_text.scan body in
  let ({ path; base } as name : Pragma_text.name), next =
    Pragma_text.name_argument e token kind tokens
  in
  if Lex.has_errors tokens || Lex.kind tokens next <> Lex.End then
    Session.fail e token (kind ^ " expects one name");
  let warn_target () =
    Session.warn e token PragmaExpectsDefinedSymbol
      "Target of INJECTIVE_FOR_INFERENCE pragma should be a defined symbol"
  in
  let find_in scope =
    if scope.Scope.ambiguous then Session.fail e token "ambiguous module name";
    Scope.find scope base
  in
  if path = [] && Context.lookup ctx base >= 0 then warn_target ()
  else
    match Option.bind (Scope.find_module e.scope path) find_in with
    | Some { entity = Session.Global { id; _ }; _ }
      when Option.is_some (Session.projection_site e id) ->
        warn_target ()
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Term.global e.core id).definition with
        | Term.Function { builtin = None; _ } ->
            Interface.mark_for_inference e.core ~loaded:e.session.loaded
              e.session.view id;
            Session.update_call_inference e
        | _ ->
            Session.warn e token UselessPragma
              "INJECTIVE_FOR_INFERENCE directive only applies to functions")
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
        warn_target ()
    | Some _ -> Session.unsupported e token (kind ^ " for " ^ base)
    | None -> not_in_scope e token (Pragma_text.spelling name)

(* Agda's [NOT_PROJECTION_LIKE]: the function is never made projection-like,
   nor is a copy that applying a module makes of it. Also clear eligibility
   when the pragma follows an already checked definition. *)
let not_projection_like (e : Session.state) ctx token name =
  let is_qualified = String.contains name '.' in
  let warn_target () =
    Session.warn e token PragmaExpectsUnambiguousProjectionOrFunction
      "Target of NOT_PROJECTION_LIKE pragma should be a function or projection"
  in
  if (not is_qualified) && Context.lookup ctx name >= 0 then warn_target ()
  else
    match Scope.find e.scope name with
    | None when not is_qualified -> not_in_scope e token name
    | Some { entity = Session.Global { id; _ }; _ } -> (
        let global = Term.global e.core id in
        match global.definition with
        | Term.Function _ when Session.Ids.mem e.session.fields id ->
            Session.unsupported e token
              "NOT_PROJECTION_LIKE for a record projection"
        | Term.Function _ ->
            Session.Ids.replace e.session.not_projection_like id ();
            global.projection_status <- Term.No_projection
        | _ ->
            Session.warn e token UselessPragma
              "NOT_PROJECTION_LIKE directive only applies to functions")
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
        warn_target ()
    | _ -> Session.unsupported e token ("NOT_PROJECTION_LIKE for " ^ name)

let display (e : Session.state) (ctx : Session.ctx) token body words =
  let is_checked =
    ctx.level = 0
    && Warnings.as_errors (Options.warning_mode e.options)
    && Display_forms.checked e body words
  in
  match words with
  | _ :: head :: _ when not is_checked ->
      (* Agda scope checks the head of a display form's left-hand side; the
         rest of the form, which agx ignores, can raise other warnings. *)
      if
        head.[0] <> '('
        && (not (String.contains head '.'))
        && Scope.find e.scope head = None
      then not_in_scope e token head
      else
        List.iter
          (Session.undecided e token)
          [ UselessPragma; InvalidDisplayForm; UnusedVariablesInDisplayForm ]
  | _ -> ()

(* The GHC backend permits value definitions for postulates.
   Foreign code is opaque to the type checker. *)
let compile_to_haskell (e : Session.state) (ctx : Session.ctx) token name =
  let is_plain_postulate id =
    let global = Term.global e.core id in
    e.file_scope && e.nesting = 0
    && (not (String.contains name '.'))
    && String.equal (Session.qualified e name) global.name
    && global.definition = Term.Axiom
    && not
         (Session.Ids.mem e.session.erased id
         || Session.Ids.mem e.session.irrelevant id)
  in
  match Scope.find e.scope name with
  | Some
      {
        entity =
          Session.Global { id; prefix = 0; parameters = 0; reexported = false };
        _;
      }
    when ctx.level = 0 && is_plain_postulate id ->
      ()
  | None when ctx.level = 0 && not (String.contains name '.') ->
      not_in_scope e token name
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
        ]

(* Agda resolves the name, which may not be in scope or not name a
   definition of the right kind. *)
let undecided_target e token =
  List.iter
    (Session.undecided e token)
    [
      NotInScope;
      UselessPragma;
      PragmaExpectsUnambiguousProjectionOrFunction;
      PragmaCompileWrongName;
    ]

let overlap_mode (e : Session.state) word id : Session.overlap =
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

let overlap (e : Session.state) token word name =
  (* Agda only warns about a pragma for a definition of another
     module or for one that is no instance, and ignores it. *)
  let is_own id =
    e.qualifier = ""
    || String.starts_with ~prefix:(e.qualifier ^ ".")
         (Term.global e.core id).name
  in
  match Scope.find e.scope name with
  | Some { entity = Session.Global { id; _ }; _ }
    when is_own id && Instances.is_instance e id ->
      if Session.Ids.mem e.session.overlap id then
        Session.fail e token ("duplicate overlap pragma for " ^ name);
      Session.Ids.replace e.session.overlap id (overlap_mode e word id)
  | Some { entity = Session.Constructors _; _ } ->
      Session.warn e token UselessPragma
        (word ^ " pragma can only be applied to instances")
  | Some _ -> Session.undecided e token UselessPragma
  | None -> not_in_scope e token name

let refuse_unsafe (e : Session.state) token word =
  if Options.safe e.options && not (Builtin_request.in_embedded_module e) then
    Option.iter (Session.fail e token) (forbidden_when_safe word)

let pragma e (ctx : Context.t) token =
  let body = pragma_body e token in
  let words = pragma_words body in
  (match words with word :: _ -> refuse_unsafe e token word | [] -> ());
  match words with
  | [ "CATCHALL" ] -> invalid_catchall e token
  | "OPTIONS" :: _ -> late_options e token
  | [ "BUILTIN"; role; name ] -> builtin e ctx token role name
  (* The block's pragmas were read before its declarations, and a
     postulate reads its polarities when it is declared. *)
  | "POLARITY" :: _ -> ()
  | "REWRITE" :: names -> Rewriting.add_rules e ctx token names
  | [ (("INLINE" | "NOINLINE") as word); name ]
    when Inline_pragmas.apply e ctx token ~word name ->
      ()
  | [ "ETA"; name ] -> eta e token name
  | "INJECTIVE_FOR_INFERENCE" :: _ -> injective_for_inference e ctx token body
  | [ "NOT_PROJECTION_LIKE"; name ] -> not_projection_like e ctx token name
  | "WARNING_ON_IMPORT" :: _ -> Usage_warnings.warn_on_import e token body
  | "WARNING_ON_USAGE" :: _ -> Usage_warnings.warn_on_usage e ctx token body
  | "DISPLAY" :: _ -> display e ctx token body words
  | "COMPILE" :: "GHC" :: name :: "=" :: code :: _
    when code <> "type" && code <> "data" ->
      compile_to_haskell e ctx token name
  | (("INLINE" | "NOINLINE" | "STATIC" | "COMPILE") as word) :: _ ->
      if word = "INLINE" then Session.undecided e token InlineNoExactSplit;
      undecided_target e token
  | "FOREIGN" :: _ -> ()
  | (("OVERLAPPABLE" | "OVERLAPPING" | "OVERLAPS" | "INCOHERENT") as word)
    :: names ->
      List.iter (overlap e token word) names
  | word :: _ -> Session.unsupported e token ("pragma " ^ word)
  | [] -> Session.fail e token "empty pragma"
