(* Parse command-line options into a request before reading any sources. *)

let usage =
  "Usage: ag2o <check|fmt|lint|prove> [OPTIONS] FILE...\n\
  \       ag2o run [OPTIONS] FILE\n\
  \       ag2o build object [OPTIONS] FILE\n\
  \       ag2o build [OPTIONS] -o OUTPUT FILE\n\
  \       ag2o dump <lossless|hir|clif> [OPTIONS] FILE\n\
  \       ag2o clean [--dry-run]\n\
  \       ag2o lsp [--include DIR]... [--no-libraries] [--infoview]\n\
  \       ag2o editor <setup|update|status|doctor|uninstall|list> [EDITOR...]"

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

module NatJit = Nat_jit
module RuntimeJit = Runtime_jit

type command =
  | Check of {
      files : input_files;
      jobs : int option;
      safe : bool;
      rewriting : bool;
      eval_mode : Term.eval_mode;
    }
  | Format of string
  | Check_format of input_files
  | Lint of input_files
  | Prove of { files : input_files; max_search : int }
  | Run of string * bool option * RuntimeJit.vector option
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
  max_total_bytes : int;
  max_steps : int;
  includes : string list;
  use_libraries : bool;
  diagnostic_mode : Diag.mode;
  color : color;
}

let step_budget = 100_000_000
let dump_byte_limit = 1024 * 1024

(* Option values collected while [Arg] scans one command line. *)
type settings = {
  mutable max_bytes : int;
  mutable max_total_bytes : int;
  mutable max_steps : int;
  mutable includes : string list;
  mutable use_libraries : bool;
  mutable files : string list;
  mutable eval_mode : Term.eval_mode;
  mutable argument : bool option;
  mutable vector : RuntimeJit.vector option;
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
    max_total_bytes = 64 * 1024 * 1024;
    max_steps = step_budget;
    includes = [];
    use_libraries = true;
    files = [];
    eval_mode = Term.Reference;
    argument = None;
    vector = None;
    naturals = None;
    unary = false;
    arena = NatJit.default_arena;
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
  match RuntimeJit.nonempty_vector_of_string value with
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
          || bytes > NatJit.maximum_arena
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
              | "cached" -> settings.eval_mode <- Term.Cached
              | "native" -> settings.eval_mode <- Term.Native
              | "projection" -> settings.eval_mode <- Term.Projection
              | _ -> settings.eval_mode <- Term.Reference ),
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
      " Maximum source bytes per file; the token limit grows with it" );
    ( "--max-total-bytes",
      Arg.Int
        (nonnegative "max-total-bytes" (fun value ->
             settings.max_total_bytes <- value)),
      " Maximum source bytes per input file and its imports together (default \
       67108864)" );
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
      " Kernel steps for each module's own check, the root file and every \
       import alike; an import's steps are not charged to its importer and \
       files do not share steps (default 100000000)" );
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
    max_total_bytes = settings.max_total_bytes;
    max_steps = settings.max_steps;
    includes = List.rev settings.includes;
    use_libraries = settings.use_libraries;
    diagnostic_mode = settings.diagnostic_mode;
    color = settings.color;
  }

(* The language server accepts only bounded include directories. *)
let parse_lsp arguments : Cli_io.lsp =
  let includes = ref [] in
  let infoview = ref false in
  let use_libraries = ref true in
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
      ( "--no-libraries",
        Arg.Clear use_libraries,
        " Do not apply the .agda-lib file that owns each module" );
      ( "--infoview",
        Arg.Set infoview,
        " Serve the infoview on 127.0.0.1 and open it in a browser" );
    ]
    (fun _ -> raise (Arg.Bad "lsp expects options only"))
    "Usage: ag2o lsp [--include DIR]... [--no-libraries] [--infoview]";
  {
    includes = List.rev !includes;
    use_libraries = !use_libraries;
    infoview = !infoview;
  }
