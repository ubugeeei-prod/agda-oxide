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
let remaining_steps result = Core.remaining_steps (Elab.core result.session)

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
  let core result = Elab.core result.session
  let rewriting_active result = Core.rewriting_active (core result)
  let rewrites result id = Core.rewrite_rules_for (core result) id <> []

  let rewrites_boolean result ~false_ ~true_ =
    let state = core result in
    state.rewriting.constructor_heads
    && (Core.rewrite_rules_for state false_ <> []
       || Core.rewrite_rules_for state true_ <> [])

  let global_count result = Core.global_count (core result)
  let global_name result id = (Core.global (core result) id).name

  let definition result id =
    let entry = Core.global (core result) id in
    (entry.type_, Elab.withheld_definition result.session id)

  let compiled_definition result id =
    let entry = Core.global (core result) id in
    (entry.type_, entry.definition)

  let natural_constructors result =
    let core = core result in
    if core.Core.nat_zero >= 0 && core.nat_suc >= 0 then
      Some (core.nat_zero, core.nat_suc)
    else None

  let boolean_constructors result =
    let core = core result in
    if core.Core.bool_false >= 0 && core.bool_true >= 0 then
      Some (core.bool_false, core.bool_true)
    else None

  let meta_term result id =
    let core = core result in
    if id < 0 || id >= Core.meta_count core then None
    else
      match core.Core.metas.(id).solution with
      | None -> None
      | Some solution -> (
          match Core.quote core 0 solution with
          | term -> Some term
          | exception Core.Resource_exhausted _ -> None)

  let within_fuel core ~steps read =
    let saved = core.Core.fuel in
    let depth = Core.depth core in
    core.fuel <- steps;
    Fun.protect
      ~finally:(fun () ->
        core.fuel <- saved;
        Core.restore_depth core depth)
      (fun () ->
        match read () with
        | value -> Some value
        | exception Core.Resource_exhausted _ -> None)

  let normal_form result ~steps term =
    let core = core result in
    let rec deep remaining value =
      if remaining = 0 then raise (Core.Resource_exhausted Core.Depth);
      match Core.force core value with
      | Core.VCon (id, fields) ->
          Core.VCon
            ( id,
              List.map
                (fun field ->
                  {
                    Core.operand_raw =
                      deep (remaining - 1) (Core.force_operand core field);
                  })
                fields )
      | other -> other
    in
    within_fuel core ~steps (fun () -> deep 100_000 (Core.eval core [] term))

  let pi_type result ~steps term =
    let core = core result in
    let expose () =
      match Core.force core (Core.eval core [] term) with
      | Core.VPi (binder, domain, codomain) ->
          Some (binder, Core.force core domain, codomain)
      | _ -> None
    in
    match within_fuel core ~steps expose with
    | Some (Some (binder, domain, codomain)) -> (
        let open_codomain () =
          Core.force core (Core.instantiate core codomain (Core.VRigid (0, [])))
        in
        match within_fuel core ~steps open_codomain with
        | Some result -> Ok (Some (binder, domain, result))
        | None -> Error `Exhausted)
    | Some None -> Ok None
    | None -> Error `Exhausted

  let meta result id =
    let core = core result in
    if id < 0 || id >= Core.meta_count core then
      invalid_arg "Check.Hir.meta: invalid index";
    let meta = core.Core.metas.(id) in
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

let guard action =
  try action () with
  | Core.Resource_exhausted Core.Literal ->
      exhausted "literal is outside the supported range"
  | Lex.Resource_exhausted _ | Parse.Resource_exhausted
  | Core.Resource_exhausted _ | Stack_overflow | Out_of_memory ->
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
            | Core.Internal _ | Invalid_argument _ | Failure _ | Not_found ->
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
            | Core.Internal _ | Invalid_argument _ | Failure _ | Not_found ->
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

let navigation_remaining_steps navigation =
  Option.map
    (fun (session, _) -> Core.remaining_steps (Elab.core session))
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
        ( Elab.Error _ | Elab.Import_failed _ | Core.Internal _
        | Core.Resource_exhausted _ | Lex.Resource_exhausted _
        | Parse.Resource_exhausted ) ) ->
      navigate (recorded session recorder)
  | Some navigate, _, _ -> navigate (no_navigation ())
  | None, _, _ -> ()

let check_syntax ?library ~session ~load ?solve ?observe ?navigate ?recorder
    ~path syntax =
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
          let session =
            try session ()
            with error ->
              navigate_empty ();
              raise error
          in
          let navigation =
            Option.map
              (fun _ ->
                match recorder with
                | Some recorder -> recorder ()
                | None -> Resolutions.create ())
              navigate
          in
          try
            let outcome =
              try
                Ok
                  (Elab.check session ~load ?solve ?observe ?navigation ?library
                     ~path syntax)
              with error -> Error error
            in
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
          | Core.Internal message ->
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
    ?rewriting ?solve ?navigate ?(path = "<source>") ?(load = fun _ -> Missing)
    syntax =
  check_syntax ?library
    ~session:(fun () -> Elab.session ?eval_mode ~max_steps ~safe ?rewriting ())
    ~load:(with_embedded load) ?solve ?navigate ~path syntax

type import_input = {
  name : string;
  path : string;
  source : Source.t;
  library : library;
}

type 'snapshot import_prefix = {
  inputs : import_input list;
  snapshot : 'snapshot;
}

type 'snapshot publication =
  | Pending
  | Unrequested
  | Finished of 'snapshot import_prefix option

type flight = {
  demand : bool Atomic.t;
  publication : Elab.Import_snapshot.t publication Atomic.t;
  ready : Semaphore.Counting.t;
}

type import_cache = {
  eval_mode : Core.eval_mode;
  safe : bool;
  rewriting : bool;
  flights : (string * flight) list Atomic.t;
}

type claim = Produce of flight | Follow of flight | Bypass

let import_cache ?(eval_mode = Core.Reference) ?(safe = false)
    ?(rewriting = false) () =
  { eval_mode; safe; rewriting; flights = Atomic.make [] }

let new_flight demand =
  {
    demand = Atomic.make demand;
    publication = Atomic.make Pending;
    ready = Semaphore.Counting.make 0;
  }

(* The registry has at most eight entries, newest first. At capacity, a new
   name replaces the oldest one whose only check finished without a second
   demand. Pending and published entries stay. *)
let rec retire_unrequested = function
  | [] -> Null
  | ((_, flight) as entry) :: rest -> (
      match (retire_unrequested rest, Atomic.get flight.publication) with
      | This kept, _ -> This (entry :: kept)
      | Null, Unrequested -> This rest
      | Null, (Pending | Finished _) -> Null)

let rec claim cache name =
  let entries = Atomic.get cache in
  match List.assoc_opt name entries with
  | Some flight -> (
      let publication = Atomic.get flight.publication in
      (match publication with
      | Pending -> Atomic.set flight.demand true
      | _ -> ());
      match publication with
      | Unrequested ->
          let flight = new_flight true in
          let entries' = (name, flight) :: List.remove_assoc name entries in
          if Atomic.compare_and_set cache entries entries' then Produce flight
          else claim cache name
      | Pending | Finished _ -> Follow flight)
  | None -> (
      let entries' =
        if List.length entries < 8 then This entries
        else retire_unrequested entries
      in
      match entries' with
      | Null -> Bypass
      | This entries' ->
          let flight = new_flight false in
          if Atomic.compare_and_set cache entries ((name, flight) :: entries')
          then Produce flight
          else claim cache name)

let publish flight result =
  Atomic.set flight.publication result;
  Semaphore.Counting.release flight.ready

let abandon flight =
  match Atomic.get flight.publication with
  | Pending -> publish flight (Finished None)
  | Unrequested | Finished _ -> ()

let await flight =
  match Atomic.get flight.publication with
  | Pending ->
      Semaphore.Counting.acquire flight.ready;
      Semaphore.Counting.release flight.ready;
      Atomic.get flight.publication
  | result -> result

let reuse_import ?library ~session ~max_steps ~path ~load ~speculate ~fits
    ~restore syntax { inputs; snapshot } =
  let root = Elab.root_name ~path syntax in
  if
    (not (fits snapshot ~max_steps))
    || List.exists (fun (input : import_input) -> input.name = root) inputs
  then check_syntax ?library ~session ~load ~path syntax
  else
    let probe, rewind = speculate () in
    let load = with_embedded probe in
    let matches (input : import_input) =
      match load input.name with
      | Loaded (path, source, library) ->
          String.equal path input.path
          && String.equal (Source.bytes source) (Source.bytes input.source)
          && library = input.library
      | Missing | Conflicting_sources _ | Refused _ -> false
    in
    let retry () =
      check_syntax ?library ~session
        ~load:(with_embedded (rewind ()))
        ~path syntax
    in
    let restored =
      if List.for_all matches inputs then restore snapshot ~max_steps else None
    in
    match restored with
    | Some session -> (
        match
          check_syntax ?library ~session:(fun () -> session) ~load ~path syntax
        with
        | Ok _ as result -> result
        | Error _ -> retry ())
    | None -> retry ()

let record_import ?library ~session ~max_steps ~path ~load ~name ~demand
    ~capture ~publish syntax =
  let inputs = ref [] and count = ref 0 and bytes = ref 0 in
  let recording = ref true in
  let load name =
    let reply = load name in
    (match reply with
    | Loaded (path, source, library) when !recording ->
        incr count;
        bytes := !bytes + Source.length source;
        if !count > 256 || !bytes > 1024 * 1024 then (
          recording := false;
          inputs := [];
          publish (Finished None))
        else inputs := { name; path; source; library } :: !inputs
    | Loaded _ | Missing | Conflicting_sources _ | Refused _ -> ());
    reply
  in
  let observe observed checked =
    if !recording then (
      recording := false;
      let result =
        if String.equal observed name && demand () then
          Finished
            (Option.map
               (fun snapshot -> { inputs = List.rev !inputs; snapshot })
               (capture checked ~max_steps))
        else Unrequested
      in
      inputs := [];
      (* Save the completed import before checking any declarations in its root. *)
      publish result)
  in
  check_syntax ?library ~session ~load ~observe ~path syntax

let check_cached ?library cache ~max_steps ~path ~load ~speculate syntax =
  let load = with_embedded load in
  let session () =
    Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
      ~rewriting:cache.rewriting ()
  in
  let fresh () = check_syntax ?library ~session ~load ~path syntax in
  match Elab.leading_import syntax with
  | None -> fresh ()
  | Some name ->
      let rec run () =
        match claim cache.flights name with
        | Bypass -> fresh ()
        | Produce flight ->
            Fun.protect
              ~finally:(fun () -> abandon flight)
              (fun () ->
                record_import ?library ~session ~max_steps ~path ~load ~name
                  ~demand:(fun () -> Atomic.get flight.demand)
                  ~capture:Elab.Import_snapshot.capture
                  ~publish:(publish flight) syntax)
        | Follow flight -> (
            match await flight with
            | Unrequested -> run ()
            | Finished (Some prefix) ->
                reuse_import ?library ~session ~max_steps ~path ~load ~speculate
                  ~fits:Elab.Import_snapshot.fits
                  ~restore:Elab.Import_snapshot.restore syntax prefix
            | Finished None | Pending -> fresh ())
      in
      run ()

let from_syntax_cached ?library cache ~max_steps ~path ~load ~speculate syntax =
  guard (fun () ->
      check_cached ?library cache ~max_steps ~path ~load ~speculate syntax)

type serial_entry =
  | Seen
  | Saved of Elab.Import_snapshot.serial import_prefix option

type serial_import_cache = {
  eval_mode : Core.eval_mode;
  safe : bool;
  rewriting : bool;
  mutable entries : (string * serial_entry) list;
  mutable has_large : bool;
}

let serial_import_cache ?(eval_mode = Core.Reference) ?(safe = false)
    ?(rewriting = false) () =
  { eval_mode; safe; rewriting; entries = []; has_large = false }

(* The list has at most eight entries, newest first. Keep finalized
   decisions and remove the oldest observation of a single demand. *)
let rec retire_oldest_seen = function
  | [] -> Null
  | ((_, state) as entry) :: rest -> (
      match (retire_oldest_seen rest, state) with
      | This kept, _ -> This (entry :: kept)
      | Null, Seen -> This rest
      | Null, Saved _ -> Null)

let from_syntax_serial ?library cache ~max_steps ~path ~load ~speculate syntax =
  guard (fun () ->
      let load = with_embedded load in
      let session () =
        Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
          ~rewriting:cache.rewriting ()
      in
      let fresh () = check_syntax ?library ~session ~load ~path syntax in
      match Elab.leading_import syntax with
      | None -> fresh ()
      | Some name -> (
          match List.assoc_opt name cache.entries with
          | Some (Saved (Some prefix)) ->
              reuse_import ?library ~session ~max_steps ~path ~load ~speculate
                ~fits:Elab.Import_snapshot.serial_fits
                ~restore:Elab.Import_snapshot.restore_serial syntax prefix
          | Some Seen ->
              let publish = function
                | Finished prefix ->
                    Option.iter
                      (fun saved ->
                        if Elab.Import_snapshot.is_large saved.snapshot then
                          cache.has_large <- true)
                      prefix;
                    cache.entries <-
                      (name, Saved prefix)
                      :: List.remove_assoc name cache.entries
                | Pending | Unrequested -> ()
              in
              record_import ?library ~session ~max_steps ~path ~load ~name
                ~demand:(fun () -> true)
                ~capture:
                  (Elab.Import_snapshot.capture_serial
                     ~allow_large:(not cache.has_large))
                ~publish syntax
          | None ->
              let entries =
                if List.length cache.entries < 8 then This cache.entries
                else retire_oldest_seen cache.entries
              in
              (match entries with
              | Null -> ()
              | This entries -> cache.entries <- (name, Seen) :: entries);
              fresh ()
          | Some (Saved None) -> fresh ()))

(* Checked import prefixes kept across editor rechecks. An entry is the
   structural checkpoint after a root's leading imports, found by the
   root's library and its significant tokens up to its last leading import,
   and valid while every recorded input resolves to the same path, library,
   and bytes. *)
type editor_entry = {
  key : string;
  inputs : import_input list;
  checkpoint : Elab.Import_snapshot.serial;
  sites : Resolutions.imported;
  entry_steps : int;
  entry_entries : int;
  entry_bytes : int;
  mutable used : int;
}

type editor_limits = {
  max_prefixes : int;
  max_steps : int;
  max_entries : int;
  max_bytes : int;
  max_inputs : int;
}

let default_editor_limits =
  {
    max_prefixes = 8;
    max_steps = 16_000_000;
    max_entries = 1_048_576;
    max_bytes = 32 * 1024 * 1024;
    max_inputs = 4096;
  }

type editor_statistics = {
  prefixes : int;
  retained_steps : int;
  retained_entries : int;
  retained_bytes : int;
  hits : int;
  captures : int;
  invalidations : int;
  evictions : int;
  refusals : int;
}

type editor_imports = {
  eval_mode : Core.eval_mode;
  safe : bool;
  rewriting : bool;
  limits : editor_limits;
  mutable prefixes : editor_entry list;
  mutable clock : int;
  mutable statistics : editor_statistics;
}

let editor_imports ?(eval_mode = Core.Reference) ?(safe = false)
    ?(rewriting = false) ?(limits = default_editor_limits) () =
  if
    limits.max_prefixes < 0 || limits.max_steps < 0 || limits.max_entries < 0
    || limits.max_bytes < 0 || limits.max_inputs < 0
  then invalid_arg "Check.editor_imports: negative limit";
  {
    eval_mode;
    safe;
    rewriting;
    limits;
    prefixes = [];
    clock = 0;
    statistics =
      {
        prefixes = 0;
        retained_steps = 0;
        retained_entries = 0;
        retained_bytes = 0;
        hits = 0;
        captures = 0;
        invalidations = 0;
        evictions = 0;
        refusals = 0;
      };
  }

let editor_statistics cache =
  let sum field = List.fold_left (fun total entry -> total + field entry) 0 in
  {
    cache.statistics with
    prefixes = List.length cache.prefixes;
    retained_steps = sum (fun entry -> entry.entry_steps) cache.prefixes;
    retained_entries = sum (fun entry -> entry.entry_entries) cache.prefixes;
    retained_bytes = sum (fun entry -> entry.entry_bytes) cache.prefixes;
  }

let tally cache update = cache.statistics <- update cache.statistics

(* What the root contributes to its import prefix: its library flags, the
   names it imports, and the spelling of its significant tokens up to its
   last leading import, each preceded by its length. Comments and layout
   before the imports do not select another prefix. *)
let editor_key ?(library = No_library) syntax (prefix : Elab.import_prefix) =
  let key = Buffer.create 1024 in
  let add text =
    Buffer.add_string key (string_of_int (String.length text));
    Buffer.add_char key ':';
    Buffer.add_string key text
  in
  (match library with
  | No_library -> add "none"
  | Library { file; flags } ->
      add "library";
      add file;
      List.iter add flags
  | Library_error message ->
      add "error";
      add message);
  add "imports";
  List.iter add prefix.imports;
  add "tokens";
  let tokens = Parse.tokens syntax in
  for token = 0 to prefix.tokens - 1 do
    if not (Lex.is_trivia (Lex.kind tokens token)) then
      add (Lex.text tokens token)
  done;
  Buffer.contents key

(* Remove the least recently used prefixes until the cache admits one more
   of the given size, or refuse a prefix larger than the whole cache. *)
let admit cache entry =
  let limits = cache.limits in
  let fits (total : editor_statistics) =
    total.prefixes < limits.max_prefixes
    && total.retained_steps + entry.entry_steps <= limits.max_steps
    && total.retained_entries + entry.entry_entries <= limits.max_entries
    && total.retained_bytes + entry.entry_bytes <= limits.max_bytes
  in
  let alone =
    1 <= limits.max_prefixes
    && entry.entry_steps <= limits.max_steps
    && entry.entry_entries <= limits.max_entries
    && entry.entry_bytes <= limits.max_bytes
  in
  if not alone then
    tally cache (fun total -> { total with refusals = total.refusals + 1 })
  else
    let rec evict () =
      if not (fits (editor_statistics cache)) then (
        let oldest =
          List.fold_left
            (fun oldest entry ->
              match oldest with
              | Some found when found.used <= entry.used -> oldest
              | _ -> Some entry)
            None cache.prefixes
        in
        Option.iter
          (fun oldest ->
            cache.prefixes <-
              List.filter (fun entry -> entry != oldest) cache.prefixes;
            tally cache (fun total ->
                { total with evictions = total.evictions + 1 }))
          oldest;
        evict ())
    in
    evict ();
    cache.prefixes <- entry :: cache.prefixes;
    tally cache (fun total -> { total with captures = total.captures + 1 })

let touch cache entry =
  cache.clock <- cache.clock + 1;
  entry.used <- cache.clock

(* Check the root and keep the checkpoint after its last leading import,
   when every import of the prefix completed and was observed in order. *)
let record_prefix ?library cache ~session ~max_steps ?navigate ~path ~load ~key
    names syntax =
  let limits = cache.limits in
  let inputs = ref [] and loads = ref 0 and bytes = ref 0 in
  let recording = ref true in
  let stop () =
    recording := false;
    inputs := []
  in
  let load name =
    let reply = load name in
    (match reply with
    | Loaded (path, source, library) when !recording ->
        incr loads;
        bytes := !bytes + Source.length source;
        if !loads > limits.max_inputs || !bytes > limits.max_bytes then (
          stop ();
          tally cache (fun total ->
              { total with refusals = total.refusals + 1 }))
        else inputs := { name; path; source; library } :: !inputs
    | Loaded _ | Missing | Conflicting_sources _ | Refused _ -> ());
    reply
  in
  (* Declaration sites are recorded even when the caller does not navigate,
     so that a later check restoring the prefix can. *)
  let recorder = ref None in
  let record () =
    let created = Resolutions.create () in
    recorder := Some created;
    created
  in
  let expected = ref names in
  let observe observed checked =
    if !recording then
      match (!expected, !recorder) with
      | [ last ], Some recorder when String.equal observed last ->
          (match Elab.Import_snapshot.capture_forked checked ~max_steps with
          | Some checkpoint ->
              let entry =
                {
                  key;
                  inputs = List.rev !inputs;
                  checkpoint;
                  sites = Resolutions.imported recorder;
                  entry_steps = Elab.Import_snapshot.serial_steps checkpoint;
                  entry_entries = Elab.Import_snapshot.serial_entries checkpoint;
                  entry_bytes = !bytes;
                  used = 0;
                }
              in
              touch cache entry;
              admit cache entry
          | None ->
              tally cache (fun total ->
                  { total with refusals = total.refusals + 1 }));
          stop ()
      | next :: rest, _ when String.equal observed next -> expected := rest
      | _ -> stop ()
  in
  let navigate = Option.value navigate ~default:ignore in
  check_syntax ?library ~session ~load ~observe ~navigate ~recorder:record ~path
    syntax

let from_syntax_editor ?library cache ~max_steps ?navigate ~path ~load
    ~speculate syntax =
  guard (fun () ->
      let session () =
        Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
          ~rewriting:cache.rewriting ()
      in
      let fresh load =
        check_syntax ?library ~session ~load:(with_embedded load) ?navigate
          ~path syntax
      in
      let prefix = Elab.import_prefix syntax in
      match prefix.imports with
      | [] -> fresh load
      | names -> (
          let key = editor_key ?library syntax prefix in
          let record load =
            record_prefix ?library cache ~session ~max_steps ?navigate ~path
              ~load:(with_embedded load) ~key names syntax
          in
          match List.find_opt (fun entry -> entry.key = key) cache.prefixes with
          | None -> record load
          | Some entry -> (
              let root = Elab.root_name ~path syntax in
              if
                entry.entry_steps > max_steps
                || List.exists
                     (fun (input : import_input) -> input.name = root)
                     entry.inputs
              then fresh load
              else
                let probe, rewind = speculate () in
                let probe = with_embedded probe in
                let matches (input : import_input) =
                  match probe input.name with
                  | Loaded (path, source, library) ->
                      String.equal path input.path
                      && library = input.library
                      && String.equal (Source.bytes source)
                           (Source.bytes input.source)
                  | Missing | Conflicting_sources _ | Refused _ -> false
                in
                if not (List.for_all matches entry.inputs) then (
                  cache.prefixes <-
                    List.filter (fun other -> other != entry) cache.prefixes;
                  tally cache (fun total ->
                      { total with invalidations = total.invalidations + 1 });
                  record (rewind ()))
                else
                  match
                    Elab.Import_snapshot.restore_serial entry.checkpoint
                      ~max_steps
                  with
                  | None -> fresh (rewind ())
                  | Some restored -> (
                      touch cache entry;
                      tally cache (fun total ->
                          { total with hits = total.hits + 1 });
                      (* The recorded steps include the root's own work up
                         to its last import, which the restored check does
                         again. Its fuel there becomes the recorded
                         remainder, as in a check of every import. *)
                      let core = Elab.core restored in
                      core.fuel <- max_steps;
                      let expected = ref names in
                      let observe observed _ =
                        match !expected with
                        | [ last ] when String.equal observed last ->
                            expected := [];
                            core.fuel <- max_steps - entry.entry_steps
                        | next :: rest when String.equal observed next ->
                            expected := rest
                        | _ -> expected := []
                      in
                      match
                        check_syntax ?library
                          ~session:(fun () -> restored)
                          ~load:probe ~observe ?navigate
                          ~recorder:(fun () -> Resolutions.restore entry.sites)
                          ~path syntax
                      with
                      | Error { kind = Resource; _ }
                        when cache.eval_mode <> Core.Reference ->
                          (* An evaluation cache starts empty in a restored
                             session, so its step count can differ. *)
                          fresh (rewind ())
                      | result -> result))))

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
  | Core.Families cache -> (cache.hits, cache.native_hits)
  | Uncached | Projections _ -> (0, 0)

let projection_hits checked = Core.projection_hits checked.session.core
