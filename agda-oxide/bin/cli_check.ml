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

let with_source ~read_source ~max_bytes budget path use =
  let display = if path = "-" then "<stdin>" else one_line path in
  let input = if path = "-" then Io.Stdin else Io.File path in
  let* source =
    read_source input ~limit:(min max_bytes budget.bytes)
    |> Result.map_error (read_failure display)
  in
  budget.bytes <- budget.bytes - Source.length source;
  use ~display source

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
let check_summary ~mode ~color display result =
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

let check_file ~mode ~color ~cache ~(reader : Io.reader) ~use_libraries
    ~max_bytes ~includes budget path =
  with_source ~read_source:reader.read ~max_bytes budget path
    (fun ~display source ->
      let files = files_of_read ~use_libraries { read = reader.read } in
      let+ result =
        check_source ~cache:(Concurrent cache) ~files ~max_bytes ~includes
          budget ~path ~display source
      in
      check_summary ~mode ~color display result)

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
  if err <> "" then write_flushed Io.Stderr err;
  status

(* Keep source and budget ownership on each worker. Return bounded diagnostic
   text and publish the results in input order on the calling domain. *)
let check_files ~reader ~use_libraries ~mode ~color ~jobs ~max_bytes
    ~max_total_bytes ~max_steps ~includes ~safe ~rewriting ~eval_mode files =
  let cache = Check.import_cache ~safe ~rewriting ~eval_mode () in
  Parallel.map ~max_workers:jobs
    (fun path ->
      check_file ~mode ~color ~cache ~reader ~use_libraries ~max_bytes ~includes
        { steps = max_steps; bytes = max_total_bytes }
        path
      |> Result.map_error (format_failure ~mode ~color))
    files

(* Standard input is read on the calling domain, so only requests that name
   several files are checked on worker domains. *)
let parallel_files ~jobs ({ first; rest } : Request.input_files) =
  if jobs > 1 && rest <> [] && first <> "-" && not (List.mem "-" rest) then
    Some (first :: rest)
  else None

(* An import's checked image can first help its third use. *)
let serial_cache ~safe ~rewriting ~eval_mode (files : Request.input_files) =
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

let process ~max_bytes budget run path =
  with_source ~read_source:Io.read ~max_bytes budget path
    (fun ~display source ->
      try run ~path ~display source
      with Lex.Resource_exhausted _ | Fmt.Resource_exhausted ->
        Error (Tooling_limit display))

let process_inputs ~max_bytes budget run ({ first; rest } : Request.input_files)
    =
  let process = process ~max_bytes budget run in
  let* () = process first in
  process_files process rest

let finish ~mode ~color = function
  | Ok () -> 0
  | Error failure -> write_failure (format_failure ~mode ~color failure)

let run ~reader ~reads ~use_libraries ~mode ~color ~jobs ~max_bytes
    ~max_total_bytes ~max_steps ~includes ~safe ~rewriting ~eval_mode budget
    files =
  let jobs =
    match jobs with Some value -> value | None -> Parallel.available ()
  in
  match parallel_files ~jobs files with
  | Some paths ->
      check_files ~reader ~use_libraries ~mode ~color ~jobs ~max_bytes
        ~max_total_bytes ~max_steps ~includes ~safe ~rewriting ~eval_mode paths
      |> publish_checked
  | None ->
      let cache = serial_cache ~safe ~rewriting ~eval_mode files in
      process_inputs ~max_bytes budget
        (fun ~path ~display source ->
          let+ checked =
            check_source ~eval_mode ?cache ~safe ~rewriting ~files:reads
              ~max_bytes ~includes budget ~path ~display source
          in
          write_checked (check_summary ~mode ~color display checked))
        files
      |> finish ~mode ~color
