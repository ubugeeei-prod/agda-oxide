(* Load a source and its imports under one source allowance. Keep worker failures as
   values until the calling domain can publish them in input order. *)

module Io = Cli_io
module Request = Cli_request
module OwningLibrary = Owning_library

let ( let* ) = Result.bind
let ( let+ ) result f = Result.map f result

let one_line text =
  String.init (Utf8.prefix_length text ~limit:4096) (fun index ->
      let byte = text.[index] in
      if Char.code byte < 32 || byte = '\x7f' then '?' else byte)

(* [steps] is the budget of each module's own check, the root and every
   import alike, so no file or import spends another's steps. [bytes] is
   what remains of the source allowance for one request, or for one file
   when files are checked on several domains. *)
type budget = { steps : int; mutable bytes : int }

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
  | Io.Input_limit -> Source_limit display
  | Io.Io_error message -> Io_failure (display, message)

let diagnostic_failure ?(recovered_output = "") display diagnostic =
  Diagnostic { display; diagnostic; recovered_output }

let resource_failure display message =
  diagnostic_failure display (Check.resource_diagnostic message)

(* How diagnostics are written. *)
type presentation = { mode : Diag.mode; color : bool }

(* One source of a request: its path, its name in messages, and its text. *)
type input = { path : string; display : string; source : Source.t }

let with_source ~read_source ~max_bytes budget path use =
  let display = if path = "-" then "<stdin>" else one_line path in
  let input = if path = "-" then Io.Stdin else Io.File path in
  let* source =
    read_source input ~limit:(min max_bytes budget.bytes)
    |> Result.map_error (read_failure display)
  in
  budget.bytes <- budget.bytes - Source.length source;
  use { path; display; source }

(* The reads that checking a source performs: imported modules, and the
   directories and library files that decide which library owns a module. *)
type files = {
  canonical_directory : string -> (string option, Io.read_error) result;
  read_import : string -> limit:int -> (Source.t option, Io.read_error) result;
  libraries : OwningLibrary.files;
  use_libraries : bool;
}

let files_of_read ~use_libraries ({ read } : Io.read) =
  {
    canonical_directory =
      (fun path -> read (Io.Canonical_directory path) ~limit:0);
    read_import = (fun path ~limit -> read (Io.Import path) ~limit);
    libraries = Io.library_files { read };
    use_libraries;
  }

(* What the sources of a request are loaded with: the reads allowed, the byte
   limit of each file, the explicit include directories, and the budget. *)
type sources = {
  files : files;
  max_bytes : int;
  includes : string list;
  budget : budget;
}

(* The library files met while checking one source. *)
type libraries = { files : files; owners : OwningLibrary.t }

let libraries files = { files; owners = OwningLibrary.create files.libraries }

(* The library that owns the module [module_name] in the file [path], and the
   include directories it and the libraries it depends on name. *)
let library libraries ~module_name path : Check.library * string list =
  if (not libraries.files.use_libraries) || path = "-" then (No_library, [])
  else OwningLibrary.resolve libraries.owners ~module_name path

(* Imported modules are files below the checked file's module root, an include
   directory of its library, or an explicit include directory. Their bytes
   count against the same input budget. *)
let loader ~libraries ~includes { max_bytes; budget; _ } path syntax =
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
        | Error Io.Input_limit -> Check.Refused (Import_limit candidate)
        | Error (Io.Io_error message) -> Check.Refused (Import_read message))
  in
  fun name ->
    match resolve name with
    | Check.Loaded (path, text, _) ->
        Check.Loaded (path, text, fst (library libraries ~module_name:name path))
    | (Check.Missing | Check.Conflicting_sources _ | Check.Refused _) as reply
      ->
        reply

let render_source_diagnostic ?(severity = Diag.Error) { mode; color } ~kind
    display (diagnostic : Check.diagnostic) =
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

let render_diagnostic presentation display (diagnostic : Check.diagnostic) =
  let render ~kind ~status =
    (status, render_source_diagnostic presentation ~kind display diagnostic)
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

(* The rejection of a module whose name does not lead from an include directory
   to its file, placed at the name in the module header. *)
let misnamed_module ~path ~display syntax =
  let tokens = Parse.tokens syntax in
  let first =
    match Parse.header syntax with Some (name, _) -> name.first | None -> 0
  in
  let position = Lex.token tokens first in
  let message =
    Printf.sprintf
      "[ModuleNameDoesntMatchFileName] The module name %s does not match the \
       file name under the supplied include directories"
      (Check.module_name ~path syntax)
  in
  diagnostic_failure display
    {
      Check.kind = Typing;
      source = Some (Lex.source tokens);
      file = None;
      start = position.#start;
      length = position.#length;
      line = position.#line;
      column = position.#column;
      message;
    }

(* An explicit include containing the input can supply its module root.
   Includes outside the input tree remain import-only fallbacks. Preserve
   library ownership and the implicit root for commands without includes. *)
let check_module_root { files; includes; _ } { path; display; _ } syntax =
  let canonical path =
    files.canonical_directory path |> Result.map_error (read_failure display)
  in
  let rec search ~file ~root ~contained = function
    | [] ->
        if contained then Error (misnamed_module ~path ~display syntax)
        else Ok ()
    | include_ :: rest -> (
        let* candidate = canonical include_ in
        match candidate with
        | Some directory when String.equal directory root -> Ok ()
        | Some directory ->
            let prefix = Filename.concat directory "" in
            let contained = contained || String.starts_with ~prefix file in
            search ~file ~root ~contained rest
        | None -> search ~file ~root ~contained rest)
  in
  if files.use_libraries || includes = [] || Lex.source_suffix path = None then
    Ok ()
  else
    let* directory = canonical (Filename.dirname path) in
    match directory with
    | None -> Error (Io_failure (display, "source directory no longer exists"))
    | Some directory ->
        let file = Filename.concat directory (Filename.basename path) in
        let root =
          List.hd (Check.import_roots ~path:file ~includes:[] syntax)
        in
        search ~file ~root ~contained:false includes

(* Call [observe] with each import that [load] finds. *)
let observed observe load name =
  let reply = load name in
  (match reply with
  | Check.Loaded (path, text, _) -> observe ~module_name:name ~path text
  | Check.Missing | Check.Conflicting_sources _ | Check.Refused _ -> ());
  reply

let with_parsed_source ?observe sources ({ path; display; source } as input) run
    =
  let* syntax =
    Result.bind
      (Check.scan ~path ~max_bytes:sources.max_bytes source)
      Check.parse
    |> Result.map_error (diagnostic_failure display)
  in
  let* () = check_module_root sources input syntax in
  let libraries = libraries sources.files in
  let library, library_includes =
    library libraries ~module_name:(Check.module_name ~path syntax) path
  in
  let load =
    loader ~libraries
      ~includes:(library_includes @ sources.includes)
      sources path syntax
  in
  let load =
    match observe with None -> load | Some observe -> observed observe load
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

let check_source ?observe ?cache ?(options = Request.default_check_options)
    sources ({ path; _ } as input) =
  let budget = sources.budget in
  with_parsed_source ?observe sources input (fun ~library ~load syntax ->
      match cache with
      | None ->
          let { Request.safe; rewriting; eval_mode } = options in
          Check.from_syntax ~eval_mode ~library ~max_steps:budget.steps ~safe
            ~rewriting ~path ~load syntax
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

(* The text of a checked file for standard error and standard output. JSON
   diagnostics stay free of unstructured reflection output. *)
let check_summary presentation display result =
  let trace =
    match presentation.mode with
    | Diag.Json -> []
    | _ ->
        List.map
          (fun message -> one_line message ^ "\n")
          (Check.debug_messages result)
  in
  let warnings =
    List.map
      (render_source_diagnostic ~severity:Warning presentation ~kind:"warning"
         display)
      (Check.warnings result)
  in
  ( String.concat "" (trace @ warnings),
    Printf.sprintf "checked %s (%d definitions)\n" display
      (Check.declarations result) )

let write_flushed stream text =
  Io.write stream text;
  Io.flush stream

let write_stdout = write_flushed Io.Stdout

let write_checked (warnings, summary) =
  if warnings <> "" then write_flushed Io.Stderr warnings;
  write_stdout summary

let publish_stdout text =
  write_stdout text;
  Ok ()

type report = { status : int; out : string; err : string }

let format_failure presentation failure =
  let report status err = { status; out = ""; err } in
  match failure with
  | Source_limit display ->
      report resource_status (source_budget_exhausted display)
  | Io_failure (display, message) ->
      report io_status
        (Printf.sprintf "%s: io: %s\n" display (one_line message))
  | Diagnostic { display; diagnostic; recovered_output } ->
      let status, err = render_diagnostic presentation display diagnostic in
      { status; out = recovered_output; err }
  | Tooling_limit display ->
      report resource_status
        (Printf.sprintf "%s: resource: tooling budget exhausted\n" display)
  | Native_rejection (display, message) ->
      (* A rejected main concerns the whole module, so it has no span. *)
      report rejected_status
        (render_source_diagnostic presentation ~kind:"native" display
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
  if err <> "" then write_flushed Io.Stderr err;
  status

(* The request a batch of files is checked for. [max_total_bytes] bounds each
   file with its imports when files are checked on several domains. *)
type batch = {
  max_bytes : int;
  max_total_bytes : int;
  max_steps : int;
  includes : string list;
  use_libraries : bool;
  options : Request.check_options;
}

let check_file presentation batch ~cache ~(reader : Io.reader) path =
  let budget = { steps = batch.max_steps; bytes = batch.max_total_bytes } in
  with_source ~read_source:reader.read ~max_bytes:batch.max_bytes budget path
    (fun input ->
      let files =
        files_of_read ~use_libraries:batch.use_libraries { read = reader.read }
      in
      let sources =
        {
          files;
          max_bytes = batch.max_bytes;
          includes = batch.includes;
          budget;
        }
      in
      let+ result = check_source ~cache:(Concurrent cache) sources input in
      check_summary presentation input.display result)

(* Keep source and budget ownership on each worker. Return bounded diagnostic
   text and publish the results in input order on the calling domain. *)
let check_files presentation batch ~reader ~(prepare_worker @ portable) ~jobs
    files =
  let { Request.safe; rewriting; eval_mode } = batch.options in
  let cache = Check.import_cache ~safe ~rewriting ~eval_mode () in
  let workers = min jobs (List.length files) in
  Parallel.map_with ~max_workers:jobs
    ~init:(fun () -> prepare_worker ~workers)
    (fun () path ->
      check_file presentation batch ~cache ~reader path
      |> Result.map_error (format_failure presentation))
    files

(* Standard input is read on the calling domain, so only requests that name
   several files are checked on worker domains. *)
let parallel_files ~jobs ({ first; rest } : Request.input_files) =
  if jobs > 1 && rest <> [] && first <> "-" && not (List.mem "-" rest) then
    Some (first :: rest)
  else None

(* An import's checked image can first help its third use. *)
let serial_cache { Request.safe; rewriting; eval_mode }
    (files : Request.input_files) =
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

let process { max_bytes; budget; _ } run path =
  with_source ~read_source:Io.read ~max_bytes budget path (fun input ->
      try run input
      with Lex.Resource_exhausted _ | Fmt.Resource_exhausted ->
        Error (Tooling_limit input.display))

let process_inputs sources run ({ first; rest } : Request.input_files) =
  let process = process sources run in
  let* () = process first in
  process_files process rest

let finish presentation = function
  | Ok () -> 0
  | Error failure -> write_failure (format_failure presentation failure)

let run presentation batch sources ~reader ~(prepare_worker @ portable) ~jobs
    files =
  let jobs =
    match jobs with Some value -> value | None -> Parallel.available ()
  in
  match parallel_files ~jobs files with
  | Some paths ->
      check_files presentation batch ~reader ~prepare_worker ~jobs paths
      |> publish_checked
  | None ->
      let options = batch.options in
      let cache = serial_cache options files in
      process_inputs sources
        (fun input ->
          let+ checked = check_source ?cache ~options sources input in
          write_checked (check_summary presentation input.display checked))
        files
      |> finish presentation
