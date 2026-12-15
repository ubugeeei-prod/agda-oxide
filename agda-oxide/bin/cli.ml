let ( let* ) = Result.bind
let ( let+ ) result f = Result.map f result

let usage =
  "Usage: ag2o <check|fmt|lint|prove> [OPTIONS] FILE...\n\
  \       ag2o run [OPTIONS] FILE\n\
  \       ag2o build object [OPTIONS] FILE\n\
  \       ag2o build [OPTIONS] -o OUTPUT FILE\n\
  \       ag2o dump <lossless|hir|clif> [OPTIONS] FILE\n\
  \       ag2o clean [--dry-run]\n\
  \       ag2o lsp [--include DIR]..."

let dump_usage =
  "Usage: ag2o dump <lossless|hir|clif> [OPTIONS] FILE\n\n\
   Print a human-readable dump for inspection and snapshot review.\n\
   CLIF lowers the checked module's main. Use clif --nat for a Nat → Nat or\n\
   Nat → Bool entry."

let run_usage =
  "Usage: ag2o run [OPTIONS] FILE\n\n\
   Execute a checked main, optionally passing --arg false or --arg true, and \
   print its result. Use --nat N,... for one or more natural inputs."

let object_usage =
  "Usage: ag2o build object [OPTIONS] FILE\n\n\
   Emit a host object for the checked module's top-level Bool or Nat main.\n\
   Use --nat for a Nat → Nat or Nat → Bool main. Write object bytes to\n\
   standard output."

let build_usage =
  "Usage: ag2o build [OPTIONS] -o OUTPUT FILE\n\
   Link a checked Bool or Nat main using host cc. Use --nat for a Nat → Nat or \
   Nat → Bool main. Use --target js to write OUTPUT as an ES module of the \
   module's top-level definitions, or of each --export NAME, with its .d.ts \
   beside it. Use --target wasm to write OUTPUT.wasm as a Wasm GC module and \
   its host module OUTPUT.mjs with OUTPUT.d.mts beside it."

let clean_usage =
  "Usage: ag2o clean [--dry-run]\n\n\
   Remove marked JavaScript, WebAssembly, and declaration files from the \
   current directory. Keep files tracked by Git. Use --dry-run to list the \
   files without removing them."

type dump = Lossless | Hir | Clif

type dump_request = {
  stage : dump;
  unary : bool;
  arena : int;
  max_dump_bytes : int;
}

type command_kind =
  | Checking
  | Formatting
  | Linting
  | Proving
  | Running
  | Building_object
  | Building
  | Dumping of dump

type input_files = { first : string; rest : string list }

type command =
  | Check of {
      files : input_files;
      jobs : int option;
      safe : bool;
      rewriting : bool;
      eval_mode : Core.eval_mode;
    }
  | Format of string
  | Check_format of input_files
  | Lint of input_files
  | Prove of { files : input_files; max_search : int }
  | Run of string * bool option * Runtime_jit.vector option
  | Run_naturals of string * int array * int
  | Build_object of { file : string; unary : bool; arena : int }
  | Build of { file : string; output : string; unary : bool; arena : int }
  | Build_web of {
      file : string;
      output : string;
      roots : string list option;
      wasm : bool;
    }
  | Dump of dump_request * string

type color = Auto | Always | Never

type request = {
  command : command;
  max_bytes : int;
  max_steps : int;
  includes : string list;
  use_libraries : bool;
  diagnostic_mode : Diag.mode;
  color : color;
}

let one_line text =
  String.init (Utf8.prefix_length text ~limit:4096) (fun index ->
      let byte = text.[index] in
      if Char.code byte < 32 || byte = '\x7f' then '?' else byte)

(* Work that remains for one request, or for one file when files are checked
   on several domains. *)
type budget = { mutable steps : int; mutable bytes : int }

(* The exit statuses of a failed request. 70 is EX_SOFTWARE. *)
let rejected_status = 1
let usage_status = 2
let resource_status = 3
let io_status = 4
let internal_status = 70

type failure =
  | Source_limit of string
  | Io_failure of string * string
  | Diagnostic of {
      display : string;
      diagnostic : Check.diagnostic;
      recovered_output : string;
    }
  | Tooling_limit of string
  | Native_rejection of string * string
  | Needs_formatting of string
  | Lint_findings
  | Usage of string
  | Protocol of string
  | Internal of string

let read_failure display = function
  | Cli_io.Input_limit -> Source_limit display
  | Cli_io.Io_error message -> Io_failure (display, message)

let diagnostic_failure ?(recovered_output = "") display diagnostic =
  Diagnostic { display; diagnostic; recovered_output }

let resource_failure display message =
  diagnostic_failure display (Check.resource_diagnostic message)

let with_source ~read_source ~max_bytes budget path use =
  let display = if path = "-" then "<stdin>" else one_line path in
  let input = if path = "-" then Cli_io.Stdin else Cli_io.File path in
  let* source =
    read_source input ~limit:(min max_bytes budget.bytes)
    |> Result.map_error (read_failure display)
  in
  budget.bytes <- budget.bytes - Source.length source;
  use ~display source

(* The reads that checking a source performs: imported modules, and the
   directories and library files that decide which library owns a module. *)
type files = {
  canonical_directory : string -> (string option, Cli_io.read_error) result;
  read_import :
    string -> limit:int -> (Source.t option, Cli_io.read_error) result;
  list_directory :
    string -> (Agda_lib.directory option, Cli_io.read_error) result;
  read_library : string -> limit:int -> (Source.t, Cli_io.read_error) result;
  list_subdirectories : string -> (string list, Cli_io.read_error) result;
  use_libraries : bool;
}

(* Any read operation, whether it performs [Cli_io.read] on the calling domain
   or calls a worker's portable reader directly. *)
type read = {
  read : 'a. 'a Cli_io.input -> limit:int -> ('a, Cli_io.read_error) result;
}

let files_of_read ~use_libraries { read } =
  {
    canonical_directory =
      (fun path -> read (Cli_io.Canonical_directory path) ~limit:0);
    read_import = (fun path ~limit -> read (Cli_io.Import path) ~limit);
    list_directory = (fun path -> read (Cli_io.Directory path) ~limit:0);
    read_library = (fun path ~limit -> read (Cli_io.File path) ~limit);
    list_subdirectories =
      (fun path -> read (Cli_io.Subdirectories path) ~limit:0);
    use_libraries;
  }

let read_error_text = function
  | Cli_io.Input_limit -> "the file is larger than 1 MiB"
  | Cli_io.Io_error message -> message

let library_byte_limit = 1024 * 1024

(* The library files met while checking one source, by starting directory and
   by file. As in Agda, the library file that owns a module gives it its
   flags, and the one that owns the checked file also gives the include
   directories. *)
type libraries = {
  files : files;
  mutable owners : (string * (Agda_lib.owner option, string) result) list;
  mutable parsed : (string * (Agda_lib.t, string) result) list;
  mutable known : (string * (string * Agda_lib.t) list) list;
}

let libraries files = { files; owners = []; parsed = []; known = [] }

(* A check meets few directories and library files, so the memo is a list. *)
let memo entries key compute =
  match List.assoc_opt key entries with
  | Some value -> (value, entries)
  | None ->
      let value = compute () in
      (value, (key, value) :: entries)

let library_owner libraries directory =
  let owner, owners =
    memo libraries.owners directory (fun () ->
        let list path =
          libraries.files.list_directory path
          |> Result.map_error read_error_text
        in
        Agda_lib.locate ~list directory
        |> Result.map_error Agda_lib.locate_error_message)
  in
  libraries.owners <- owners;
  owner

let library_file libraries file =
  let parsed, files =
    memo libraries.parsed file (fun () ->
        match libraries.files.read_library file ~limit:library_byte_limit with
        | Error error ->
            Error
              (Printf.sprintf "Failed to read library file %s.\nReason: %s" file
                 (read_error_text error))
        | Ok text ->
            Agda_lib.parse (Source.bytes text)
            |> Result.map_error (Agda_lib.error_message ~file))
  in
  libraries.parsed <- files;
  parsed

(* The libraries that a library in [directory] can depend on: those whose
   directories are beside it, each with one library file. Agda reads them
   from its libraries file instead. Files that cannot be read or parsed are
   left out. *)
let known_libraries libraries directory =
  let root = Filename.dirname directory in
  let known, entries =
    memo libraries.known root (fun () ->
        match libraries.files.list_subdirectories root with
        | Error _ -> []
        | Ok names ->
            List.filter_map
              (fun name ->
                match
                  libraries.files.list_directory (Filename.concat root name)
                with
                | Ok (Some { Agda_lib.path; library_files = [ file ]; _ }) -> (
                    let file = Filename.concat path file in
                    match library_file libraries file with
                    | Ok library -> Some (file, library)
                    | Error _ -> None)
                | _ -> None)
              names)
  in
  libraries.known <- entries;
  known

(* The library that owns the module [module_name] in the file [path], and the
   include directories it and the libraries it depends on name. *)
let library libraries ~module_name path : Check.library * string list =
  if (not libraries.files.use_libraries) || path = "-" then (No_library, [])
  else
    match library_owner libraries (Filename.dirname path) with
    | Error message -> (Library_error ("[LibraryError] " ^ message), [])
    | Ok None -> (No_library, [])
    | Ok (Some owner) -> (
        match Agda_lib.too_far_down owner ~module_name with
        | Some message -> (Library_error message, [])
        | None -> (
            match library_file libraries owner.file with
            | Error message -> (Library_error ("[LibraryError] " ^ message), [])
            | Ok parsed -> (
                let directory = Filename.dirname owner.file in
                let includes (file, (library : Agda_lib.t)) =
                  List.map
                    (Filename.concat (Filename.dirname file))
                    library.includes
                in
                let own = includes (owner.file, parsed) in
                match parsed.depends with
                | [] ->
                    (Library { file = owner.file; flags = parsed.flags }, own)
                | _ -> (
                    let known = known_libraries libraries directory in
                    (* The catalogue holds only the libraries beside this
                       one. Agda may find the others in its libraries
                       file, so they are left to [--include], as before. *)
                    match Agda_lib.dependencies ~known parsed with
                    | Ok (found, _missing) ->
                        ( Library { file = owner.file; flags = parsed.flags },
                          own @ List.concat_map includes found )
                    | Error error ->
                        ( Library_error (Agda_lib.resolve_error_message error),
                          [] )))))

(* Imported modules are files below the checked file's module root, an include
   directory of its library, or an explicit include directory. Their bytes
   count against the same input budget. *)
let loader ~libraries ~max_bytes ~includes budget path syntax =
  let roots = Check.import_roots ~path ~includes syntax in
  let resolve =
    Check.resolve_import ~roots ~read:(fun candidate ->
        match
          libraries.files.read_import candidate
            ~limit:(min max_bytes budget.bytes)
        with
        | Ok None -> Check.Missing
        | Ok (Some text) ->
            budget.bytes <- budget.bytes - Source.length text;
            Check.Loaded (candidate, text, No_library)
        | Error Cli_io.Input_limit -> Check.Refused (Import_limit candidate)
        | Error (Cli_io.Io_error message) -> Check.Refused (Import_read message))
  in
  fun name ->
    match resolve name with
    | Check.Loaded (path, text, _) ->
        Check.Loaded (path, text, fst (library libraries ~module_name:name path))
    | (Check.Missing | Check.Conflicting_sources _ | Check.Refused _) as reply
      ->
        reply

let render_source_diagnostic ?(severity = Diag.Error) ~mode ~color ~kind display
    (diagnostic : Check.diagnostic) =
  let display =
    match diagnostic.file with Some file -> one_line file | None -> display
  in
  let span =
    Diag.span ?source:diagnostic.source ~path:display ~start:diagnostic.start
      ~length:diagnostic.length ~line:diagnostic.line ~column:diagnostic.column
      ()
  in
  let diagnosis =
    {
      Diag.severity;
      code = kind;
      message = diagnostic.message;
      primary = { span; message = "" };
      related = [];
      notes = [];
      fixes = [];
    }
  in
  try Diag.render ~color mode diagnosis
  with Diag.Resource_exhausted ->
    Diag.render ~color mode
      {
        diagnosis with
        message = one_line diagnostic.message ^ "…";
        notes = [ "Diagnostic text was truncated to the output budget." ];
      }

let source_budget_exhausted display =
  Printf.sprintf "%s: resource: source byte budget exhausted\n" display

let render_diagnostic ~mode ~color display (diagnostic : Check.diagnostic) =
  let render ~kind ~status =
    (status, render_source_diagnostic ~mode ~color ~kind display diagnostic)
  in
  match diagnostic.kind with
  | Check.Lexical -> render ~kind:"lexical" ~status:rejected_status
  | Check.Syntax -> render ~kind:"syntax" ~status:rejected_status
  | Check.Typing -> render ~kind:"typing" ~status:rejected_status
  | Check.Resource -> render ~kind:"resource" ~status:resource_status
  | Check.Import_error (Import_limit path) ->
      (resource_status, source_budget_exhausted (one_line path))
  | Check.Import_error (Import_read message) ->
      (io_status, "ag2o: io: " ^ one_line message ^ "\n")

(* An explicit include containing the input can supply its module root.
   Includes outside the input tree remain import-only fallbacks. Preserve
   library ownership and the implicit root for commands without includes. *)
let check_module_root files ~includes ~path ~display syntax =
  if files.use_libraries || includes = [] || Lex.source_suffix path = None then
    Ok ()
  else
    let canonical path =
      files.canonical_directory path |> Result.map_error (read_failure display)
    in
    let* directory = canonical (Filename.dirname path) in
    match directory with
    | None -> Error (Io_failure (display, "source directory no longer exists"))
    | Some directory ->
        let file = Filename.concat directory (Filename.basename path) in
        let root =
          List.hd (Check.import_roots ~path:file ~includes:[] syntax)
        in
        let rec search contained = function
          | include_ :: rest -> (
              let* candidate = canonical include_ in
              match candidate with
              | Some dir when String.equal dir root -> Ok ()
              | Some dir ->
                  search
                    (contained
                    || String.starts_with ~prefix:(Filename.concat dir "") file
                    )
                    rest
              | None -> search contained rest)
          | [] when not contained -> Ok ()
          | [] ->
              let tokens = Parse.tokens syntax in
              let first =
                match Parse.header syntax with
                | Some (name, _) -> name.first
                | None -> 0
              in
              let pos = Lex.token tokens first in
              let message =
                Printf.sprintf
                  "[ModuleNameDoesntMatchFileName] The module name %s does not \
                   match the file name under the supplied include directories"
                  (Check.module_name ~path syntax)
              in
              Error
                (diagnostic_failure display
                   {
                     Check.kind = Typing;
                     source = Some (Lex.source tokens);
                     file = None;
                     start = pos.#start;
                     length = pos.#length;
                     line = pos.#line;
                     column = pos.#column;
                     message;
                   })
        in
        search false includes

let with_parsed_source ?observe ~files ~max_bytes ~includes budget ~path
    ~display source run =
  let* syntax =
    Result.bind (Check.scan ~path ~max_bytes source) Check.parse
    |> Result.map_error (diagnostic_failure display)
  in
  let* () = check_module_root files ~includes ~path ~display syntax in
  let libraries = libraries files in
  let library, library_includes =
    library libraries ~module_name:(Check.module_name ~path syntax) path
  in
  let load =
    loader ~libraries ~max_bytes
      ~includes:(library_includes @ includes)
      budget path syntax
  in
  let load =
    match observe with
    | None -> load
    | Some observe ->
        fun name ->
          let reply = load name in
          (match reply with
          | Check.Loaded (path, text, _) -> observe ~module_name:name ~path text
          | Check.Missing | Check.Conflicting_sources _ | Check.Refused _ -> ());
          reply
  in
  Result.map_error (diagnostic_failure display) (run ~library ~load syntax)

(* Speculative validation uses the real loader and allowance. A fresh retry
   replays the prefix of requests it has in common with validation. *)
let speculate_imports budget load () =
  let initial = budget.bytes in
  let recorded = ref [] in
  let count = ref 0 in
  let probe name =
    let reply = load name in
    if !count < 256 then (
      incr count;
      recorded := (name, budget.bytes, reply) :: !recorded);
    reply
  in
  let rewind () =
    budget.bytes <- initial;
    let remaining = ref (List.rev !recorded) in
    fun name ->
      match !remaining with
      | (seen, bytes, reply) :: rest when String.equal seen name ->
          remaining := rest;
          budget.bytes <- bytes;
          reply
      | _ ->
          remaining := [];
          load name
  in
  (probe, rewind)

type import_cache =
  | Concurrent of Check.import_cache
  | Sequential of Check.serial_import_cache

let check_source ?observe ?eval_mode ?cache ?(safe = false) ?rewriting ~files
    ~max_bytes ~includes budget ~path ~display source =
  with_parsed_source ?observe ~files ~max_bytes ~includes budget ~path ~display
    source (fun ~library ~load syntax ->
      match cache with
      | None ->
          Check.from_syntax ?eval_mode ~library ~max_steps:budget.steps ~safe
            ?rewriting ~path ~load syntax
      | Some (Concurrent cache) ->
          Check.from_syntax_cached ~library cache ~max_steps:budget.steps ~path
            ~load
            ~speculate:(speculate_imports budget load)
            syntax
      | Some (Sequential cache) ->
          Check.from_syntax_serial ~library cache ~max_steps:budget.steps ~path
            ~load
            ~speculate:(speculate_imports budget load)
            syntax)

(* Keep JSON diagnostics free of unstructured reflection output. *)
let check_summary ~mode ~color budget display result =
  budget.steps <- Check.remaining_steps result;
  let trace =
    match mode with
    | Diag.Json -> ""
    | _ ->
        let messages = Check.debug_messages result in
        String.concat "" (List.map (fun s -> one_line s ^ "\n") messages)
  in
  ( trace
    ^ String.concat ""
        (List.map
           (render_source_diagnostic ~severity:Warning ~mode ~color
              ~kind:"warning" display)
           (Check.warnings result)),
    Printf.sprintf "checked %s (%d definitions)\n" display
      (Check.declarations result) )

let check_file ~mode ~color ~cache ~reader ~use_libraries ~max_bytes ~includes
    budget path =
  with_source ~read_source:reader.Cli_io.read ~max_bytes budget path
    (fun ~display source ->
      let files = files_of_read ~use_libraries { read = reader.read } in
      let+ result =
        check_source ~cache:(Concurrent cache) ~files ~max_bytes ~includes
          budget ~path ~display source
      in
      check_summary ~mode ~color budget display result)

let step_budget = 100_000_000
let byte_budget = 64 * 1024 * 1024

let write_flushed stream text =
  Cli_io.write stream text;
  Cli_io.flush stream

let write_stdout = write_flushed Cli_io.Stdout

let write_checked (warnings, summary) =
  if warnings <> "" then write_flushed Cli_io.Stderr warnings;
  write_stdout summary

let publish_stdout text =
  write_stdout text;
  Ok ()

type report = { status : int; out : string; err : string }

let format_failure ~mode ~color failure =
  let report status err = { status; out = ""; err } in
  match failure with
  | Source_limit display ->
      report resource_status (source_budget_exhausted display)
  | Io_failure (display, message) ->
      report io_status
        (Printf.sprintf "%s: io: %s\n" display (one_line message))
  | Diagnostic { display; diagnostic; recovered_output } ->
      let status, err = render_diagnostic ~mode ~color display diagnostic in
      { status; out = recovered_output; err }
  | Tooling_limit display ->
      report resource_status
        (Printf.sprintf "%s: resource: tooling budget exhausted\n" display)
  | Native_rejection (display, message) ->
      (* A rejected main concerns the whole module, so it has no span. *)
      report rejected_status
        (render_source_diagnostic ~mode ~color ~kind:"native" display
           { (Check.resource_diagnostic message) with kind = Check.Typing })
  | Needs_formatting display ->
      report rejected_status (Printf.sprintf "%s: needs formatting\n" display)
  | Lint_findings -> report rejected_status ""
  | Usage message -> report usage_status (message ^ "\n")
  | Protocol message ->
      report usage_status ("ag2o: protocol: " ^ one_line message ^ "\n")
  | Internal message ->
      report internal_status ("ag2o: internal error: " ^ one_line message ^ "\n")

let write_failure { status; out; err } =
  if out <> "" then write_stdout out;
  if err <> "" then write_flushed Cli_io.Stderr err;
  status

(* Keep source and budget ownership on each worker. Return bounded diagnostic
   text and publish the results in input order on the calling domain. *)
let check_files ~reader ~use_libraries ~mode ~color ~jobs ~max_bytes ~max_steps
    ~includes ~safe ~rewriting ~eval_mode files =
  let cache = Check.import_cache ~safe ~rewriting ~eval_mode () in
  Parallel.map ~max_workers:jobs
    (fun path ->
      check_file ~mode ~color ~cache ~reader ~use_libraries ~max_bytes ~includes
        { steps = max_steps; bytes = byte_budget }
        path
      |> Result.map_error (format_failure ~mode ~color))
    files

(* Standard input is read on the calling domain, so only requests that name
   several files are checked on worker domains. *)
let parallel_files ~jobs { first; rest } =
  if jobs > 1 && rest <> [] && first <> "-" && not (List.mem "-" rest) then
    Some (first :: rest)
  else None

(* An import's checked image can first help its third use. *)
let serial_cache ~safe ~rewriting ~eval_mode files =
  match files.rest with
  | [] | [ _ ] -> None
  | _ ->
      Some
        (Sequential (Check.serial_import_cache ~safe ~rewriting ~eval_mode ()))

(* Process files in order until the first failure. *)
let rec process_files process = function
  | [] -> Ok ()
  | file :: rest -> (
      match process file with
      | Ok () -> process_files process rest
      | Error _ as failure -> failure)

(* Publish worker results in input order. The first failure ends the request
   after the results before it. *)
let publish_checked results =
  match process_files (Result.map write_checked) results with
  | Ok () -> 0
  | Error report -> write_failure report

let dump_byte_limit = 1024 * 1024

let native_entry checked path =
  let module_name = Check.module_name ~path (Check.syntax checked) in
  let name = module_name ^ ".main" in
  let rec find id =
    if id < Check.Hir.first_definition then None
    else if String.equal (Check.Hir.global_name checked id) name then Some id
    else find (id - 1)
  in
  find (Check.Hir.global_count checked - 1)

let with_native_entry ~path ~display ~check source use =
  let* checked = check source in
  let* entry =
    match native_entry checked path with
    | Some entry -> Ok entry
    | None -> Error (Native_rejection (display, "expected a top-level main"))
  in
  use checked ~entry
  |> Result.map_error (function
       | Scalar.Limit reason -> resource_failure display reason
       | Scalar.Unsupported_entry reason ->
           Native_rejection (display, "cannot lower main: " ^ reason)
       | Scalar.Backend_error reason -> Internal reason)

let native_value_text = function
  | Runtime_jit.Bool true -> "true\n"
  | Runtime_jit.Bool false -> "false\n"
  | Runtime_jit.Nat value -> string_of_int value ^ "\n"

(* A rejected parse still dumps its tokens, unless parsing ran out of
   resources. *)
let dump_lossless ~path ~display ~max_bytes ~max_dump_bytes source =
  let tokens = Lex.scan_literate ~path ~max_bytes source in
  try
    match Check.parse tokens with
    | Ok parsed -> Ok (Lossless_dump.render ~max_bytes:max_dump_bytes parsed)
    | Error failure ->
        let recovered_output =
          if failure.kind = Check.Resource then ""
          else Lossless_dump.render_tokens ~max_bytes:max_dump_bytes tokens
        in
        Error (diagnostic_failure ~recovered_output display failure)
  with Lossless_dump.Resource_exhausted _ ->
    Error (resource_failure display "lossless dump budget exhausted")

let dump_ir ~path ~display ~max_bytes ~check
    { stage; unary; arena; max_dump_bytes } source =
  let dump_resource message = Error (resource_failure display message) in
  match stage with
  | Lossless -> dump_lossless ~path ~display ~max_bytes ~max_dump_bytes source
  | Hir -> (
      let* checked = check source in
      match Hir_dump.render ~max_bytes:max_dump_bytes checked with
      | Ok text -> Ok text
      | Error error -> dump_resource (Hir_dump.error_message error))
  | Clif ->
      with_native_entry ~path ~display ~check source
        (if unary then
           Nat_jit.dump ~front_end:Nat_erased.front_end ~arena
             ~max_bytes:max_dump_bytes
         else Clif_dump.render ~max_bytes:max_dump_bytes)

(* Proof search steps and solved goals are shared by every file of one
   request. *)
type search_budget = { mutable search : int; mutable goals : int }

let prove_source ~files ~max_bytes ~includes budget search ~path ~display source
    =
  let+ result =
    with_parsed_source ~files ~max_bytes ~includes budget ~path ~display source
      (fun ~library ~load syntax ->
        Prove.from_syntax ~library ~max_steps:budget.steps ~path ~load
          ~max_search:search.search ~max_goals:search.goals syntax)
  in
  budget.steps <- Check.remaining_steps result.checked;
  search.search <- result.remaining_search;
  search.goals <- search.goals - List.length result.solutions;
  let tokens = Parse.tokens (Check.syntax result.checked) in
  List.iter
    (fun (solution : Prove.solution) ->
      let token = Lex.token tokens solution.token in
      write_stdout
        (Printf.sprintf "proof %s:%d:%d\n%s\n" display token.#line token.#column
           solution.replacement))
    result.solutions;
  if result.solutions = [] then
    write_stdout (Printf.sprintf "no goals %s\n" display)

let lint_diagnosis ~display ~source (diagnostic : Lint.diagnostic) =
  let span ~start ~length =
    Diag.span ~source ~path:display ~start ~length ~line:diagnostic.line
      ~column:diagnostic.column ()
  in
  let fixes =
    match diagnostic.fix with
    | None -> []
    | Some edit ->
        [
          {
            Diag.span = span ~start:edit.start ~length:edit.removed;
            replacement = edit.inserted;
            message = "apply the formatting fix";
          };
        ]
  in
  {
    Diag.severity = Warning;
    code = "lint";
    message = diagnostic.message;
    primary =
      {
        span = span ~start:diagnostic.start ~length:diagnostic.length;
        message = "";
      };
    related = [];
    notes = [];
    fixes;
  }

let lint_source ~mode ~color ~display ~source tokens =
  let result = Lint.inspect tokens in
  List.iter
    (fun diagnostic ->
      Cli_io.write Cli_io.Stderr
        (Diag.render ~color mode (lint_diagnosis ~display ~source diagnostic)))
    result.diagnostics;
  if result.omitted <> 0 then (
    Cli_io.write Cli_io.Stderr
      (Printf.sprintf "%s: %d more diagnostics omitted\n" display result.omitted);
    Cli_io.flush Cli_io.Stderr);
  if Lint.clean result then Ok () else Error Lint_findings

(* Option values collected while [Arg] scans one command line. *)
type settings = {
  mutable max_bytes : int;
  mutable max_steps : int;
  mutable includes : string list;
  mutable use_libraries : bool;
  mutable files : string list;
  mutable eval_mode : Core.eval_mode;
  mutable argument : bool option;
  mutable vector : Runtime_jit.vector option;
  mutable naturals : int array option;
  mutable unary : bool;
  mutable arena : int;
  mutable check_format : bool;
  mutable max_search : int;
  mutable jobs : int option;
  mutable safe : bool;
  mutable rewriting : bool;
  mutable max_dump_bytes : int;
  mutable output : string option;
  mutable target_js : bool;
  mutable target_wasm : bool;
  mutable roots : string list;
  mutable diagnostic_mode : Diag.mode;
  mutable color : color;
}

let default_settings () =
  {
    max_bytes = 16 * 1024 * 1024;
    max_steps = step_budget;
    includes = [];
    use_libraries = true;
    files = [];
    eval_mode = Core.Reference;
    argument = None;
    vector = None;
    naturals = None;
    unary = false;
    arena = Nat_jit.default_arena;
    check_format = false;
    max_search = 4096;
    jobs = None;
    safe = false;
    rewriting = false;
    max_dump_bytes = dump_byte_limit;
    output = None;
    target_js = false;
    target_wasm = false;
    roots = [];
    diagnostic_mode = Diag.Rich;
    color = Auto;
  }

let nonnegative name set value =
  if value < 0 then raise (Arg.Bad (name ^ " must be nonnegative"));
  set value

let vector_argument value =
  match Runtime_jit.nonempty_vector_of_string value with
  | Some xs -> xs
  | None -> raise (Arg.Bad "--vector expects comma-separated natural numbers")

let natural_arguments text =
  let invalid () =
    raise (Arg.Bad "--nat expects 1 to 4096 comma-separated natural numbers")
  in
  let length = String.length text in
  if length = 0 || length > 81_920 then invalid ();
  let rec count i n =
    if n > 4096 then invalid ();
    if i = length then n
    else count (i + 1) (if text.[i] = ',' then n + 1 else n)
  in
  let inputs = Array.make (count 0 1) 0 in
  let rec read slot start i n =
    if i = length || text.[i] = ',' then (
      if start = i then invalid ();
      inputs.(slot) <- n;
      if i < length then read (slot + 1) (i + 1) (i + 1) 0)
    else
      let digit = Char.code text.[i] - Char.code '0' in
      if digit < 0 || digit > 9 || n > (max_int - digit) / 10 then invalid ();
      read slot start (i + 1) ((n * 10) + digit)
  in
  read 0 0 0 0;
  inputs

let natural_lines outputs =
  let buffer = Buffer.create (8 * Array.length outputs) in
  let rec digits n =
    if n >= 10 then digits (n / 10);
    Buffer.add_char buffer (Char.chr (48 + (n mod 10)))
  in
  Array.iter
    (fun n ->
      digits n;
      Buffer.add_char buffer '\n')
    outputs;
  Buffer.contents buffer

(* The products of a checked native entry: a value, the result lines of a
   batch, or a host object. *)

let run_main ~argument ~vector checked ~entry =
  match argument with
  | None -> Runtime_jit.run checked ~entry
  | Some input ->
      Result.map
        (fun plan -> Runtime_jit.interpret plan input)
        (Runtime_jit.specialize ?vector checked ~entry ~argument:(Some input))

let boolean_lines outputs =
  String.concat ""
    (Array.to_list
       (Array.map (fun b -> if b = 0 then "false\n" else "true\n") outputs))

let run_naturals inputs arena checked ~entry =
  let* kind = Nat_jit.kind checked ~entry in
  let* program =
    Nat_jit.prepare ~front_end:Nat_erased.front_end ~arena checked ~entry
  in
  let+ outputs = Nat_jit.batch program inputs in
  match kind with
  | Nat_jit.Natural -> natural_lines outputs
  | Nat_jit.Boolean -> boolean_lines outputs

let object_byte_limit = 1024 * 1024

(* TypeScript looks for [x.d.mts] beside [x.mjs] and [x.d.ts] beside
   [x.js]. *)
let declaration_path output =
  let strip suffix =
    String.sub output 0 (String.length output - String.length suffix)
  in
  if String.ends_with ~suffix:".mjs" output then strip ".mjs" ^ ".d.mts"
  else if String.ends_with ~suffix:".js" output then strip ".js" ^ ".d.ts"
  else output ^ ".d.ts"

let host_object ~unary ~arena checked ~entry =
  let max_bytes = object_byte_limit in
  if unary then
    let* kind = Nat_jit.kind checked ~entry in
    let* allocates =
      Nat_jit.uses_arena ~front_end:Nat_erased.front_end checked ~entry
    in
    let+ bytes =
      Nat_jit.object_code ~front_end:Nat_erased.front_end ~arena ~max_bytes
        checked ~entry
    in
    let result_kind =
      match kind with
      | Nat_jit.Natural -> Lower.Nat_function
      | Nat_jit.Boolean -> Lower.Bool_function
    in
    { Lower.bytes; result_kind; arena = (if allocates then arena else 0) }
  else
    let* program = Lower.lower checked ~entry in
    Lower.object_file ~max_bytes program

let unary_option settings =
  ( "--nat",
    Arg.Unit (fun () -> settings.unary <- true),
    " Use a Nat → Nat or Nat → Bool function with a runtime argument" )

(* The caller bounds the memory of a run. The source cannot request it. *)
let arena_option settings =
  ( "--arena-bytes",
    Arg.Int
      (fun bytes ->
        if
          bytes < 16
          || bytes > Nat_jit.maximum_arena
          || bytes land (bytes - 1) <> 0
        then
          raise
            (Arg.Bad
               "--arena-bytes must be a power of two from 16 to 1073741824");
        settings.arena <- bytes),
    "N Arena bytes for each input of a --nat program (default 1048576)" )

let mode_options settings = function
  | Proving ->
      [
        ( "--max-search",
          Arg.Int
            (nonnegative "max-search" (fun value ->
                 settings.max_search <- value)),
          " Shared proof search budget" );
      ]
  | Checking ->
      [
        ( "--eval-mode",
          Arg.Symbol
            ( [ "reference"; "cached"; "native"; "projection" ],
              function
              | "cached" -> settings.eval_mode <- Core.Cached
              | "native" -> settings.eval_mode <- Core.Native
              | "projection" -> settings.eval_mode <- Core.Projection
              | _ -> settings.eval_mode <- Core.Reference ),
          "MODE Select the type-checking evaluator (default: reference)" );
        ( "--jobs",
          Arg.Int
            (fun value ->
              if value <= 0 then raise (Arg.Bad "jobs must be positive");
              settings.jobs <- Some value),
          "N Check files on up to N domains (default: all available)" );
        ( "--safe",
          Arg.Unit (fun () -> settings.safe <- true),
          " Apply safe mode to every checked module" );
        ( "--rewriting",
          Arg.Unit (fun () -> settings.rewriting <- true),
          " Enable rewrite rules by default in every checked module" );
      ]
  | Formatting ->
      [
        ( "--check",
          Arg.Unit (fun () -> settings.check_format <- true),
          " Check formatting without writing output" );
      ]
  | (Building | Building_object) as mode ->
      let natural = unary_option settings in
      if mode = Building_object then [ natural; arena_option settings ]
      else
        [
          natural;
          arena_option settings;
          ( "-o",
            Arg.String (fun path -> settings.output <- Some path),
            "PATH New executable, or the ES module with --target js" );
          ( "--target",
            Arg.Symbol
              ( [ "native"; "js"; "wasm" ],
                fun target ->
                  settings.target_js <- target = "js" || target = "wasm";
                  settings.target_wasm <- target = "wasm" ),
            "TARGET native (default), js or wasm" );
          ( "--export",
            Arg.String (fun name -> settings.roots <- name :: settings.roots),
            "NAME With --target js or wasm, export this top-level definition" );
        ]
  | Dumping stage ->
      (if stage = Clif then [ unary_option settings; arena_option settings ]
       else [])
      @ [
          ( "--max-dump-bytes",
            Arg.Int
              (fun value ->
                if value < 1 || value > dump_byte_limit then
                  raise
                    (Arg.Bad "--max-dump-bytes must be between 1 and 1048576");
                settings.max_dump_bytes <- value),
            "N Maximum dump bytes (up to 1 MiB)" );
        ]
  | Running ->
      [
        ( "--arg",
          Arg.Symbol
            ( [ "false"; "true" ],
              fun value ->
                if Option.is_some settings.argument then
                  raise (Arg.Bad "run expects at most one Boolean argument");
                settings.argument <- Some (value = "true") ),
          "BOOL Pass a runtime Boolean argument to main" );
        ( "--nat",
          Arg.String
            (fun text ->
              if Option.is_some settings.naturals then
                raise (Arg.Bad "run expects at most one --nat list");
              settings.naturals <- Some (natural_arguments text)),
          "N,... Compile a Nat → Nat or Nat → Bool main once and run it on \
           each input" );
        arena_option settings;
        ( "--vector",
          Arg.String
            (fun value ->
              if Option.is_some settings.vector then
                raise (Arg.Bad "run expects at most one vector");
              settings.vector <- Some (vector_argument value)),
          "N,... Pass a nonempty vector of natural numbers after the Boolean" );
      ]
  | Linting -> []

let common_options settings =
  [
    ( "--diagnostics",
      Arg.Symbol
        ( [ "rich"; "compact"; "json" ],
          function
          | "rich" -> settings.diagnostic_mode <- Rich
          | "compact" -> settings.diagnostic_mode <- Compact
          | _ -> settings.diagnostic_mode <- Json ),
      "MODE Diagnostic presentation: rich, compact, or json" );
    ( "--color",
      Arg.Symbol
        ( [ "auto"; "always"; "never" ],
          function
          | "always" -> settings.color <- Always
          | "never" -> settings.color <- Never
          | _ -> settings.color <- Auto ),
      "MODE ANSI styling for rich diagnostics" );
    ( "-",
      Arg.Unit (fun () -> settings.files <- "-" :: settings.files),
      " Read standard input" );
    ( "--max-bytes",
      Arg.Int
        (nonnegative "max-bytes" (fun value -> settings.max_bytes <- value)),
      " Maximum source bytes per file" );
    ( "--include",
      Arg.String
        (fun directory -> settings.includes <- directory :: settings.includes),
      "DIR Also resolve imported modules under DIR" );
    ( "--no-libraries",
      Arg.Unit (fun () -> settings.use_libraries <- false),
      " Do not apply the .agda-lib file that owns each module" );
    ( "--max-steps",
      Arg.Int
        (nonnegative "max-steps" (fun value -> settings.max_steps <- value)),
      " Shared typing work budget" );
  ]

let mode_usage = function
  | Dumping _ -> dump_usage
  | Running -> run_usage
  | Building_object -> object_usage
  | Building -> build_usage
  | Checking | Formatting | Linting | Proving -> usage

let input_files settings =
  match List.rev settings.files with
  | [] -> raise (Arg.Bad "expected at least one file")
  | first :: rest -> { first; rest }

let mode_command mode settings files =
  let single_file message =
    match files.rest with
    | [] -> files.first
    | _ :: _ -> raise (Arg.Bad message)
  in
  match mode with
  | Checking ->
      Check
        {
          files;
          jobs = settings.jobs;
          safe = settings.safe;
          rewriting = settings.rewriting;
          eval_mode = settings.eval_mode;
        }
  | Formatting when settings.check_format -> Check_format files
  | Formatting ->
      Format
        (single_file
           "fmt writes one file to stdout; use --check for multiple files")
  | Linting -> Lint files
  | Proving -> Prove { files; max_search = settings.max_search }
  | Running -> (
      let file = single_file "run expects exactly one file" in
      match settings.naturals with
      | Some inputs ->
          if Option.is_some settings.argument || Option.is_some settings.vector
          then raise (Arg.Bad "--nat cannot be combined with --arg or --vector");
          Run_naturals (file, inputs, settings.arena)
      | None ->
          if Option.is_some settings.vector && Option.is_none settings.argument
          then raise (Arg.Bad "--vector requires --arg");
          Run (file, settings.argument, settings.vector))
  | Building_object ->
      Build_object
        {
          file = single_file "build object expects exactly one file";
          unary = settings.unary;
          arena = settings.arena;
        }
  | Building ->
      let file = single_file "build expects exactly one file" in
      let output =
        match settings.output with
        | Some path when path <> "" && path <> "-" -> path
        | _ -> raise (Arg.Bad "build requires -o OUTPUT")
      in
      if settings.target_js then (
        if settings.unary then
          raise (Arg.Bad "--nat applies only to native builds");
        let roots =
          match settings.roots with
          | [] -> None
          | roots -> Some (List.rev roots)
        in
        if settings.target_wasm && not (Filename.check_suffix output ".wasm")
        then raise (Arg.Bad "--target wasm writes an OUTPUT ending in .wasm");
        Build_web { file; output; roots; wasm = settings.target_wasm })
      else if settings.roots <> [] then
        raise (Arg.Bad "--export requires --target js")
      else
        Build { file; output; unary = settings.unary; arena = settings.arena }
  | Dumping stage ->
      Dump
        ( {
            stage;
            unary = settings.unary;
            arena = settings.arena;
            max_dump_bytes = settings.max_dump_bytes;
          },
          single_file "dump expects exactly one file" )

let parse_request mode arguments =
  let settings = default_settings () in
  Arg.parse_argv ~current:(ref 0) arguments
    (mode_options settings mode @ common_options settings)
    (fun file -> settings.files <- file :: settings.files)
    (mode_usage mode);
  let files = input_files settings in
  let command = mode_command mode settings files in
  if List.length files.rest >= 1024 then
    raise (Arg.Bad "at most 1024 files per request");
  {
    command;
    max_bytes = settings.max_bytes;
    max_steps = settings.max_steps;
    includes = List.rev settings.includes;
    use_libraries = settings.use_libraries;
    diagnostic_mode = settings.diagnostic_mode;
    color = settings.color;
  }

let styled = function
  | Auto -> Cli_io.stderr_is_terminal ()
  | Always -> true
  | Never -> false

(* Formatting and linting need only lexically valid tokens. *)
let scan_lexically ~path ~max_bytes ~display source =
  let tokens = Lex.scan_literate ~path ~max_bytes source in
  match Check.lexical_diagnostic tokens with
  | None -> Ok tokens
  | Some diagnostic -> Error (diagnostic_failure display diagnostic)

(* Write the formatted source, or with [check] only report whether it
   differs. *)
let format_source ~path ~max_bytes ~check ~display source =
  let* tokens = scan_lexically ~path ~max_bytes ~display source in
  if check then
    if Fmt.plan tokens = [] then Ok () else Error (Needs_formatting display)
  else (
    Cli_io.write Cli_io.Stdout (Fmt.render tokens);
    Ok ())

let wasm_artifacts ~module_name ~output ~reject program =
  let lifted = Erase.lift program in
  let names = Js_emit.export_names lifted in
  let exports =
    List.filter_map
      (fun (export : Erase.export) ->
        List.find_opt (fun (_, agda) -> String.equal agda export.name) names
        |> Option.map (fun (name, _) -> (name, export.target)))
      (Erase.exports lifted)
  in
  let+ emitted =
    Wasm_emit.emit ~mark_cli_artifact:true ~exports lifted
    |> Result.map_error reject
  in
  let trusted =
    match Erase.trusted program with
    | [] -> ""
    | names -> "// Trusted bindings: " ^ String.concat ", " names ^ "\n"
  in
  let stem = Filename.remove_extension output in
  [
    (output, emitted.bytes);
    ( stem ^ ".mjs",
      trusted ^ Js_emit.generated_header ~module_name ^ emitted.glue );
    ( stem ^ ".d.mts",
      "// Generated by ag2o. Do not edit.\n\
       export declare function imports(exports: () => WebAssembly.Exports): \
       WebAssembly.Imports;\n\
       export declare function instantiate(bytes: BufferSource): \
       Promise<WebAssembly.Exports>;\n" );
  ]

let compile_web ~wasm ~roots ~output ~files ~max_bytes ~includes budget ~path
    ~display source =
  let imports = ref [] in
  let observe ~module_name ~path text =
    imports := (module_name, path, text) :: !imports
  in
  let* checked =
    check_source ~observe ~files ~max_bytes ~includes budget ~path ~display
      source
  in
  let module_name = Check.module_name ~path (Check.syntax checked) in
  let backend, language =
    if wasm then ("WASM", "WebAssembly") else ("JS", "JavaScript")
  in
  let reject message =
    Native_rejection (display, "cannot compile to " ^ language ^ ": " ^ message)
  in
  let* foreign =
    List.fold_left
      (fun parts (module_name, path, text) ->
        let* parts = parts in
        let+ part =
          Erase.foreign_pragmas ~backend ~module_name ~path text
          |> Result.map_error reject
        in
        part :: parts)
      (Ok [])
      ((module_name, path, source) :: !imports)
  in
  let* program =
    Erase.lower ?roots
      ~foreign:(Erase.merge_foreign foreign)
      checked ~module_name
    |> Result.map_error reject
  in
  if wasm then wasm_artifacts ~module_name ~output ~reject program
  else
    let emitted = Js_emit.emit ~module_name (Erase.lift program) in
    Ok
      [
        (output, emitted.javascript);
        (declaration_path output, emitted.declarations);
      ]

let execute ~reader
    {
      command;
      max_bytes;
      max_steps;
      includes;
      use_libraries;
      diagnostic_mode;
      color;
    } =
  let color = styled color in
  let budget = { steps = max_steps; bytes = byte_budget } in
  let reads = files_of_read ~use_libraries { read = Cli_io.read } in
  let check ~path ~display =
    check_source ~files:reads ~max_bytes ~includes budget ~path ~display
  in
  let process run path =
    with_source ~read_source:Cli_io.read ~max_bytes budget path
      (fun ~display source ->
        try run ~path ~display source
        with Lex.Resource_exhausted _ | Fmt.Resource_exhausted ->
          Error (Tooling_limit display))
  in
  let process_inputs run { first; rest } =
    let process = process run in
    let* () = process first in
    process_files process rest
  in
  let format ~check ~path ~display source =
    format_source ~path ~max_bytes ~check ~display source
  in
  let finish result =
    match result with
    | Ok () -> 0
    | Error failure ->
        write_failure (format_failure ~mode:diagnostic_mode ~color failure)
  in
  let process_native ~produce ~publish file =
    process
      (fun ~path ~display source ->
        let* output =
          with_native_entry ~path ~display ~check:(check ~path ~display) source
            produce
        in
        publish output)
      file
    |> finish
  in
  match command with
  | Check { files; jobs; safe; rewriting; eval_mode } -> (
      let jobs =
        match jobs with Some value -> value | None -> Parallel.available ()
      in
      match parallel_files ~jobs files with
      | Some paths ->
          check_files ~reader ~use_libraries ~mode:diagnostic_mode ~color ~jobs
            ~max_bytes ~max_steps ~includes ~safe ~rewriting ~eval_mode paths
          |> publish_checked
      | None ->
          let cache = serial_cache ~safe ~rewriting ~eval_mode files in
          process_inputs
            (fun ~path ~display source ->
              let+ checked =
                check_source ~eval_mode ?cache ~safe ~rewriting ~files:reads
                  ~max_bytes ~includes budget ~path ~display source
              in
              write_checked
                (check_summary ~mode:diagnostic_mode ~color budget display
                   checked))
            files
          |> finish)
  | Format file -> process (format ~check:false) file |> finish
  | Check_format files -> process_inputs (format ~check:true) files |> finish
  | Lint files ->
      process_inputs
        (fun ~path ~display source ->
          let* tokens = scan_lexically ~path ~max_bytes ~display source in
          lint_source ~mode:diagnostic_mode ~color ~display ~source tokens)
        files
      |> finish
  | Prove { files; max_search } ->
      let search = { search = max_search; goals = 64 } in
      process_inputs
        (prove_source ~files:reads ~max_bytes ~includes budget search)
        files
      |> finish
  | Run_naturals (file, inputs, arena) ->
      process_native
        ~produce:(run_naturals inputs arena)
        ~publish:publish_stdout file
  | Run (file, argument, vector) ->
      process_native
        ~produce:(run_main ~argument ~vector)
        ~publish:(fun value -> publish_stdout (native_value_text value))
        file
  | Build_object { file; unary; arena } ->
      process_native
        ~produce:(host_object ~unary ~arena)
        ~publish:(fun obj -> publish_stdout obj.Lower.bytes)
        file
  | Build { file; output; unary; arena } ->
      process_native
        ~produce:(host_object ~unary ~arena)
        ~publish:(fun object_file ->
          Cli_io.link ~output object_file
          |> Result.map_error (fun message ->
                 Io_failure (one_line output, message)))
        file
  | Build_web { file; output; roots; wasm } ->
      process
        (fun ~path ~display source ->
          let* artifacts =
            compile_web ~wasm ~roots ~output ~files:reads ~max_bytes ~includes
              budget ~path ~display source
          in
          Cli_io.write_files artifacts
          |> Result.map_error (fun message ->
                 Io_failure (one_line output, message)))
        file
      |> finish
  | Dump (request, file) ->
      process
        (fun ~path ~display source ->
          let+ text =
            dump_ir ~path ~display ~max_bytes ~check:(check ~path ~display)
              request source
          in
          write_stdout text)
        file
      |> finish

let clean ~dry_run =
  match Cli_io.clean ~dry_run with
  | Ok files ->
      List.iter (fun path -> write_stdout (one_line path ^ "\n")) files;
      0
  | Error error ->
      let failure =
        match error with
        | Cli_io.Clean_limit -> Tooling_limit "clean"
        | Cli_io.Clean_io message -> Io_failure ("clean", message)
      in
      write_failure (format_failure ~mode:Diag.Rich ~color:false failure)

(* The language server accepts only bounded include directories. *)
let parse_lsp_includes arguments =
  let includes = ref [] in
  let add_include directory =
    if directory = "" || List.length !includes = 64 then
      raise (Arg.Bad "lsp expects up to 64 nonempty include directories");
    includes := directory :: !includes
  in
  Arg.parse_argv ~current:(ref 0) arguments
    [
      ( "--include",
        Arg.String add_include,
        "DIR Resolve imported modules under DIR" );
    ]
    (fun _ -> raise (Arg.Bad "lsp expects options only"))
    "Usage: ag2o lsp [--include DIR]...";
  List.rev !includes

let main ~reader arguments =
  let print_line text =
    write_stdout (text ^ "\n");
    0
  in
  (* [Arg] treats the first element as the program name, so a subcommand's
     arguments start at its last word. *)
  let after words =
    Array.sub arguments words (Array.length arguments - words)
  in
  (* Native and dump output is binary; source tools write text. *)
  let execute_mode ~binary mode ~words =
    if binary then Cli_io.use_binary_streams ();
    parse_request mode (after words) |> execute ~reader
  in
  match Array.to_list arguments with
  | [ _; "--help" ] | [ _; "-h" ] -> print_line usage
  | [ _; "--version" ] -> print_line "ag2o (development)"
  | _ :: "build" :: "object" :: _ ->
      execute_mode ~binary:true Building_object ~words:2
  | [ _; "build"; ("--help" | "-h") ] ->
      print_line (build_usage ^ "\n\n" ^ object_usage)
  | _ :: "run" :: _ -> execute_mode ~binary:true Running ~words:1
  | _ :: "build" :: _ -> execute_mode ~binary:true Building ~words:1
  | [ _; "dump"; ("--help" | "-h") ] -> print_line dump_usage
  | _ :: "dump" :: "lossless" :: _ ->
      execute_mode ~binary:true (Dumping Lossless) ~words:2
  | _ :: "dump" :: "hir" :: _ ->
      execute_mode ~binary:true (Dumping Hir) ~words:2
  | _ :: "dump" :: "clif" :: _ ->
      execute_mode ~binary:true (Dumping Clif) ~words:2
  | _ :: "lsp" :: _ ->
      let includes = parse_lsp_includes (after 1) in
      Cli_io.use_binary_streams ();
      Cli_io.serve_lsp includes
  | _ :: "check" :: _ -> execute_mode ~binary:false Checking ~words:1
  | _ :: "fmt" :: _ -> execute_mode ~binary:false Formatting ~words:1
  | _ :: "lint" :: _ -> execute_mode ~binary:false Linting ~words:1
  | _ :: "prove" :: _ -> execute_mode ~binary:false Proving ~words:1
  | [ _; "clean" ] -> clean ~dry_run:false
  | [ _; "clean"; "--dry-run" ] -> clean ~dry_run:true
  | [ _; "clean"; ("--help" | "-h") ] -> print_line clean_usage
  | _ :: "clean" :: _ -> raise (Arg.Bad clean_usage)
  | _ -> raise (Arg.Bad usage)

(* The knee of the measured curve: decision 0455. *)
let checking_space_overhead = 320

(* The runtime reads each comma-separated item by its first letter. *)
let chooses_space_overhead parameters =
  List.exists
    (fun item -> String.starts_with ~prefix:"o" item)
    (String.split_on_char ',' parameters)

let batch_space_overhead arguments ~runtime_parameters =
  let checks =
    match Array.to_list arguments with
    | _ :: ("check" | "prove" | "run" | "build") :: _
    | _ :: "dump" :: ("hir" | "clif") :: _ ->
        true
    | _ -> false
  in
  match runtime_parameters with
  | Some parameters when chooses_space_overhead parameters -> None
  | _ -> if checks then Some checking_space_overhead else None

(* A long batch keeps checked imports and grows the live heap module by
   module. Once the major heap passes 8 Mi words (64 MiB), the margin above
   the live heap that 320 allows costs more memory than its time saves:
   decision 0506. *)
let large_heap_words = 8 * 1024 * 1024
let large_heap_space_overhead = 160

type space_overhead_watch = bool Atomic.t

let space_overhead_watch () = Atomic.make false

let lowered_space_overhead watch ~heap_words =
  if Atomic.get watch || heap_words <= large_heap_words then None
  else (
    Atomic.set watch true;
    Some large_heap_space_overhead)

let run ~reader ~console arguments =
  Cli_io.handle ~reader ~console (fun () ->
      let result =
        match main ~reader arguments with
        | status -> Ok status
        | exception Arg.Help message ->
            Cli_io.write Cli_io.Stdout message;
            Ok 0
        | exception Arg.Bad message -> Error (Usage message)
        | exception Sys_error message -> Error (Io_failure ("ag2o", message))
        | exception Json_rpc.Framing_error message -> Error (Protocol message)
        | exception error -> Error (Internal (Printexc.to_string error))
      in
      match result with
      | Ok status -> status
      | Error failure ->
          write_failure (format_failure ~mode:Diag.Rich ~color:false failure))
