type t = {
  syntax : Parse.t;
  session : Elab.session;
  warnings : Warnings.report list;
}

type import_error = Elab.import_error =
  | Import_limit of string
  | Import_read of string

type library = Elab.library =
  | No_library
  | Library of { file : string; flags : string list }
  | Library_error of string

type import = Elab.import =
  | Missing
  | Loaded of string * Source.t * library
  | Conflicting_sources of string * string
  | Refused of import_error

type loader = Elab.loader

let module_name = Elab.root_name

let import_roots ~path ~includes syntax =
  let depth =
    match Parse.header syntax with
    | None -> 0
    | Some (name, _) ->
        let name = Parse.name_text (Parse.tokens syntax) name in
        List.length (String.split_on_char '.' name) - 1
  in
  let rec up directory count =
    if count = 0 then directory else up (Filename.dirname directory) (count - 1)
  in
  let directory = if path = "-" then "." else Filename.dirname path in
  up directory depth :: includes

let resolve_import ~roots ~read name =
  let components = String.split_on_char '.' name in
  if
    List.exists
      (fun part ->
        part = "" || String.contains part '/' || String.contains part '\\'
        || String.contains part '\000')
      components
  then Missing
  else
    (* Preserve the search order for ordinary sources. After a hit, the
       earlier formats have already missed in every root. Probe only
       the remaining formats of this module in the selected root, using
       the same reader and limits as the first hit. *)
    let stem = String.concat Filename.dir_sep components in
    let rec unique root first found = function
      | [] -> found
      | suffix :: rest -> (
          match read (Filename.concat root (stem ^ suffix)) with
          | Missing -> unique root first found rest
          | Loaded (other, _, _) -> Conflicting_sources (first, other)
          | (Refused _ | Conflicting_sources _) as failure -> failure)
    in
    let rec formats = function
      | [] -> Missing
      | suffix :: rest -> search (stem ^ suffix) rest roots
    and search relative remaining = function
      | [] -> formats remaining
      | root :: rest -> (
          match read (Filename.concat root relative) with
          | Missing -> search relative remaining rest
          | Loaded (path, _, _) as reply -> unique root path reply remaining
          | (Refused _ | Conflicting_sources _) as failure -> failure)
    in
    formats Lex.source_suffixes

type kind =
  | Lexical
  | Syntax
  | Typing
  | Resource
  | Import_error of import_error

type diagnostic = {
  kind : kind;
  source : Source.t option;
  file : string option;
  start : int;
  length : int;
  line : int;
  column : int;
  message : string;
}

let declarations result = Elab.definitions result.session
let debug_messages result = Elab.debug_messages result.session

let warnings result =
  let tokens = Parse.tokens result.syntax in
  List.map
    (fun (report : Warnings.report) ->
      let token = Lex.token tokens report.token in
      {
        kind = Typing;
        source = Some (Lex.source tokens);
        file = None;
        start = token.#start;
        length = token.#length;
        line = token.#line;
        column = token.#column;
        message = "[" ^ Warnings.name report.warning ^ "] " ^ report.message;
      })
    result.warnings

let syntax result = result.syntax
let remaining_steps result = Term.remaining_steps (Elab.core result.session)

module Hir = struct
  let source_bytes result =
    Source.length (Lex.source (Parse.tokens result.syntax))

  let module_name result =
    match Parse.header result.syntax with
    | None -> None
    | Some (name, _) ->
        let tokens = Parse.tokens result.syntax in
        let first = Lex.token tokens name.first in
        let last = Lex.token tokens name.last in
        Some
          ( Source.bytes (Lex.source tokens),
            first.#start,
            last.#start + last.#length - first.#start )

  let first_definition = Elab.first_definition
  let core result : Term.t = Elab.core result.session
  let rewriting_active result = Eval.rewriting_active (core result)
  let rewrites result id = Term.rewrite_rules_for (core result) id <> []

  let rewrites_boolean result ~false_ ~true_ =
    let state = core result in
    state.rewriting.constructor_heads
    && (Term.rewrite_rules_for state false_ <> []
       || Term.rewrite_rules_for state true_ <> [])

  let global_count result = Term.global_count (core result)
  let global_name result id = (Term.global (core result) id).name

  let definition result id =
    let entry = Term.global (core result) id in
    (entry.type_, Elab.withheld_definition result.session id)

  let compiled_definition result id =
    let entry = Term.global (core result) id in
    (entry.type_, entry.definition)

  let natural_constructors result =
    let core = core result in
    if core.nat_zero >= 0 && core.nat_suc >= 0 then
      Some (core.nat_zero, core.nat_suc)
    else None

  let boolean_constructors result =
    let core = core result in
    if core.bool_false >= 0 && core.bool_true >= 0 then
      Some (core.bool_false, core.bool_true)
    else None

  let meta_term result id =
    let core = core result in
    if id < 0 || id >= Term.meta_count core then None
    else
      match core.metas.(id).solution with
      | None -> None
      | Some solution -> (
          match Eval.quote core 0 solution with
          | term -> Some term
          | exception Term.Resource_exhausted _ -> None)

  let within_fuel (core : Term.t) ~steps read =
    let saved = core.fuel in
    let depth = Term.depth core in
    core.fuel <- steps;
    Fun.protect
      ~finally:(fun () ->
        core.fuel <- saved;
        Term.restore_depth core depth)
      (fun () ->
        match read () with
        | value -> Some value
        | exception Term.Resource_exhausted _ -> None)

  let normal_form result ~steps term =
    let core = core result in
    let rec deep remaining value =
      if remaining = 0 then raise (Term.Resource_exhausted Term.Depth);
      match Eval.force core value with
      | Term.VCon (id, fields) ->
          Term.VCon
            ( id,
              List.map
                (fun field ->
                  {
                    Term.operand_raw =
                      deep (remaining - 1) (Eval.force_operand core field);
                  })
                fields )
      | other -> other
    in
    within_fuel core ~steps (fun () -> deep 100_000 (Eval.eval core [] term))

  let pi_type result ~steps term =
    let core = core result in
    let expose () =
      match Eval.force core (Eval.eval core [] term) with
      | Term.VPi (binder, domain, codomain) ->
          Some (binder, Eval.force core domain, codomain)
      | _ -> None
    in
    match within_fuel core ~steps expose with
    | Some (Some (binder, domain, codomain)) -> (
        let open_codomain () =
          Eval.force core (Eval.instantiate core codomain (Term.VRigid (0, [])))
        in
        match within_fuel core ~steps open_codomain with
        | Some result -> Ok (Some (binder, domain, result))
        | None -> Error `Exhausted)
    | Some None -> Ok None
    | None -> Error `Exhausted

  let meta result id =
    let core = core result in
    if id < 0 || id >= Term.meta_count core then
      invalid_arg "Check.Hir.meta: invalid index";
    let meta = core.metas.(id) in
    (meta.origin, meta.frozen, meta.kept, meta.solution)
end

(* Used only on a lexical failure, once per request. Normal checking reads the
   positions already stored on tokens. Byte offsets remain the diagnostic origin. *)
let location source offset =
  let bytes = Source.bytes source in
  let position = ref 0 in
  let line = ref 1 in
  let column = ref 1 in
  while !position < offset do
    let decoded = Utf8.decode bytes ~offset:!position in
    if decoded.#scalar = 13 || decoded.#scalar = 10 then (
      incr line;
      column := 1;
      if
        decoded.#scalar = 13
        && !position + 1 < offset
        && bytes.[!position + 1] = '\n'
      then incr position)
    else if decoded.#scalar = 9 then
      column := !column + 8 - ((!column - 1) land 7)
    else if !position <> 0 || decoded.#scalar <> 0xfeff then incr column;
    position := !position + decoded.#width
  done;
  (!line, !column)

let at_token tokens kind index message =
  let token = Lex.token tokens index in
  Error
    {
      kind;
      source = Some (Lex.source tokens);
      file = None;
      start = token.#start;
      length = token.#length;
      line = token.#line;
      column = token.#column;
      message;
    }

let lexical_message = function
  | Lex.Invalid_utf8 -> "invalid UTF-8 byte sequence"
  | Lex.Invalid_literate -> "invalid or missing literate Agda code block"
  | Lex.Control_character -> "unexpected control character"
  | Lex.Invalid_name -> "invalid Agda name"
  | Lex.Unterminated_comment -> "unterminated block comment"
  | Lex.Unterminated_literal -> "unterminated literal"
  | Lex.Unterminated_hole -> "unterminated goal"
  | Lex.Unterminated_markup -> "unterminated html block: expected ⟧"
  | Lex.Unterminated_splice -> "unterminated markup splice: expected }"
  | Lex.Invalid_markup -> "unexpected character in a tag"

let lexical_diagnostic tokens =
  match Lex.diagnostics tokens with
  | diagnostic :: _ ->
      let line, column = location (Lex.source tokens) diagnostic.start in
      Some
        {
          kind = Lexical;
          source = Some (Lex.source tokens);
          file = None;
          start = diagnostic.start;
          length = diagnostic.length;
          line;
          column;
          message = lexical_message diagnostic.error;
        }
  | [] when Lex.has_errors tokens ->
      Some
        {
          kind = Lexical;
          source = Some (Lex.source tokens);
          file = None;
          start = 0;
          length = 0;
          line = 1;
          column = 1;
          message = "source contains lexical errors";
        }
  | [] -> None

let resource_diagnostic message =
  {
    kind = Resource;
    source = None;
    file = None;
    start = 0;
    length = 0;
    line = 1;
    column = 1;
    message;
  }

let exhausted message = Error (resource_diagnostic message)

let resource_message = function
  | Term.Literal -> "literal is outside the supported range"
  | Term.Steps | Term.Depth | Term.Globals | Term.Metas ->
      "checking resource budget exhausted"

let guard action =
  try action () with
  | Term.Resource_exhausted resource -> exhausted (resource_message resource)
  | Lex.Resource_exhausted resource ->
      exhausted
        (match resource with
        | Lex.Source_bytes -> "source byte limit exceeded"
        | Lex.Tokens -> "source token limit exceeded"
        | Lex.Nesting -> "source nesting limit exceeded")
  | Parse.Resource_exhausted | Stack_overflow | Out_of_memory ->
      exhausted "checking resource budget exhausted"

let scan ?(path = "<source>") ?max_bytes source =
  guard (fun () -> Ok (Lex.scan_literate ~path ?max_bytes source))

let parse tokens =
  guard (fun () ->
      match lexical_diagnostic tokens with
      | Some diagnostic -> Error diagnostic
      | None -> (
          try Ok (Parse.parse tokens)
          with Parse.Error diagnostic ->
            at_token tokens Syntax diagnostic.token diagnostic.message))

(* Builtin modules come from the embedded library unless a loader overrides
   them. No file is read unless the caller supplies a loader that does. *)
let embedded name =
  match Library.find name with
  | Some text -> Loaded ("<builtin>/" ^ name, Source.of_string text, No_library)
  | None -> Missing

let builtin_source = Library.find

let with_embedded load name =
  match load name with
  | Missing -> embedded name
  | (Loaded _ | Conflicting_sources _ | Refused _) as reply -> reply

(* What a check resolved, printed into an index the first time it is asked
   for. Until then it keeps the session that the recorded values belong to. *)
type navigation = {
  recorded : (Elab.session * Resolutions.t) option;
  mutable index : Navigation.t option;
  mutable highlights : Navigation.highlight list option;
  earlier : navigation list;
      (* Checks of earlier versions of the same byte positions, oldest
         first, whose occurrences stand where this check has none. *)
}

let rec navigation_index navigation =
  match navigation.index with
  | Some index -> index
  | None ->
      let own =
        match navigation.recorded with
        | None -> Navigation.empty
        | Some (session, recorder) -> (
            try Elab.navigation session recorder
            with
            | Term.Internal _ | Invalid_argument _ | Failure _ | Not_found ->
              Navigation.empty)
      in
      let index =
        match navigation.earlier with
        | [] -> own
        | earlier ->
            let indexes = List.map navigation_index earlier @ [ own ] in
            Navigation.build ~source_length:max_int
              ~truncated:(List.exists Navigation.truncated indexes)
              (List.concat_map Navigation.occurrences indexes)
      in
      navigation.index <- Some index;
      index

let rec navigation_highlights navigation =
  match navigation.highlights with
  | Some highlights -> highlights
  | None ->
      let own =
        match navigation.recorded with
        | None -> []
        | Some (session, recorder) -> (
            try Elab.highlights session recorder
            with
            | Term.Internal _ | Invalid_argument _ | Failure _ | Not_found ->
              [])
      in
      let highlights =
        match navigation.earlier with
        | [] -> own
        | earlier ->
            (* The latest check's class of an occurrence wins. *)
            let table = Hashtbl.create 256 in
            List.iter
              (fun (highlight : Navigation.highlight) ->
                Hashtbl.replace table highlight.offset highlight)
              (List.concat_map navigation_highlights earlier @ own);
            List.sort
              (fun (left : Navigation.highlight) right ->
                Int.compare left.offset right.offset)
              (Hashtbl.fold (fun _ highlight all -> highlight :: all) table [])
      in
      navigation.highlights <- Some highlights;
      highlights

let no_navigation () =
  { recorded = None; index = None; highlights = None; earlier = [] }

let recorded session recorder =
  {
    recorded = Some (session, recorder);
    index = None;
    highlights = None;
    earlier = [];
  }

(* What a global of the recorded check is, and where it is declared, for
   printed terms that link their names. *)
let navigation_global navigation id =
  match navigation.recorded with
  | None -> None
  | Some (session, recorder) -> (
      match Elab.global_kind session id with
      | kind -> Some (kind, Resolutions.Ints.find_opt recorder.sites id)
      | exception (Invalid_argument _ | Not_found) -> None)

let navigation_remaining_steps navigation =
  Option.map
    (fun (session, _) -> Term.remaining_steps (Elab.core session))
    navigation.recorded

let after ~earlier navigation =
  {
    navigation with
    earlier = navigation.earlier @ earlier;
    index = None;
    highlights = None;
  }

(* The navigation index covers what was resolved before checking stopped,
   whatever stopped it. *)
let navigated navigate session recorder outcome =
  match (navigate, recorder, outcome) with
  | Some navigate, Some recorder, Ok _ -> navigate (recorded session recorder)
  | ( Some navigate,
      Some recorder,
      Error
        ( Elab.Error _ | Elab.Import_failed _ | Elab.Module_exhausted _
        | Term.Internal _ | Term.Resource_exhausted _ | Lex.Resource_exhausted _
        | Parse.Resource_exhausted ) ) ->
      navigate (recorded session recorder)
  | Some navigate, _, _ -> navigate (no_navigation ())
  | None, _, _ -> ()

let rec check_syntax ?library ?boundary ~session ~load ?solve ?interact ?observe
    ?navigate ?recorder ~path syntax =
  elaborate ?navigate ~path syntax (fun () ->
      let session = session () in
      let navigation =
        Option.map
          (fun _ ->
            match recorder with
            | Some recorder -> recorder ()
            | None -> Resolutions.create ())
          navigate
      in
      ( session,
        navigation,
        fun () ->
          Elab.check ?boundary session ~load ?solve ?interact ?observe
            ?navigation ?library ~path syntax ))

(* Check [syntax] with the session, navigation, and elaboration that [start]
   gives, reporting what stops it as a diagnostic. A check that continues
   from a checkpoint starts with the checkpoint's session and navigation. *)
and elaborate ?navigate ~path syntax start =
  let tokens = Parse.tokens syntax in
  let navigate_empty () =
    Option.iter (fun navigate -> navigate (no_navigation ())) navigate
  in
  guard (fun () ->
      match lexical_diagnostic tokens with
      | Some diagnostic ->
          navigate_empty ();
          Error diagnostic
      | None -> (
          let session, navigation, run =
            try start ()
            with error ->
              navigate_empty ();
              raise error
          in
          let navigation = Option.bind navigate (fun _ -> navigation) in
          try
            let outcome = try Ok (run ()) with error -> Error error in
            navigated navigate session navigation outcome;
            let warnings =
              match outcome with
              | Ok warnings -> warnings
              | Error error -> raise error
            in
            Ok { syntax; session; warnings }
          with
          | Elab.Import_failed failure ->
              let file, message =
                match failure with
                | Import_limit path ->
                    (Some path, "source byte budget exhausted")
                | Import_read message -> (None, message)
              in
              Error
                {
                  kind = Import_error failure;
                  file;
                  message;
                  source = None;
                  start = 0;
                  length = 0;
                  line = 1;
                  column = 1;
                }
          | Elab.Module_exhausted (resource, diagnostic) ->
              Error
                {
                  kind = Resource;
                  source = Some diagnostic.source;
                  file =
                    (if String.equal diagnostic.path path then None
                     else Some diagnostic.path);
                  start = diagnostic.start;
                  length = diagnostic.length;
                  line = diagnostic.line;
                  column = diagnostic.column;
                  message = resource_message resource;
                }
          | Elab.Error diagnostic ->
              Error
                {
                  kind = Typing;
                  source = Some diagnostic.source;
                  file =
                    (if String.equal diagnostic.path path then None
                     else Some diagnostic.path);
                  start = diagnostic.start;
                  length = diagnostic.length;
                  line = diagnostic.line;
                  column = diagnostic.column;
                  message = diagnostic.message;
                }
          | Term.Internal message ->
              Error
                {
                  kind = Typing;
                  source = Some (Lex.source tokens);
                  file = None;
                  start = 0;
                  length = 0;
                  line = 1;
                  column = 1;
                  message = "internal error: " ^ message;
                }))

let from_syntax ?eval_mode ?library ?(max_steps = 100_000_000) ?(safe = false)
    ?rewriting ?solve ?interact ?navigate ?(path = "<source>")
    ?(load = fun _ -> Missing) syntax =
  check_syntax ?library
    ~session:(fun () -> Elab.session ?eval_mode ~max_steps ~safe ?rewriting ())
    ~load:(with_embedded load) ?solve ?interact ?navigate ~path syntax

let run ?eval_mode ?library ?max_bytes ?max_steps ?safe ?rewriting ?solve
    ?navigate ?path ?load source =
  match Result.bind (scan ?path ?max_bytes source) parse with
  | Ok syntax ->
      from_syntax ?eval_mode ?library ?max_steps ?safe ?rewriting ?solve
        ?navigate ?path ?load syntax
  | Error _ as failure ->
      Option.iter (fun navigate -> navigate (no_navigation ())) navigate;
      failure

let eval_hits checked =
  match checked.session.core.evaluation with
  | Term.Families cache -> (cache.hits, cache.native_hits)
  | Uncached | Projections _ -> (0, 0)

let projection_hits checked = Term.projection_hits checked.session.core
