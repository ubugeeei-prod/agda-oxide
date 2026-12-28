module CliCheck = Cli_check
module CliEditor = Cli_editor
module Io = Cli_io
module Request = Cli_request

let ( let* ) = Result.bind
let ( let+ ) result f = Result.map f result

let one_line, diagnostic_failure, resource_failure =
  CliCheck.(one_line, diagnostic_failure, resource_failure)

let write_stdout, publish_stdout, write_failure, format_failure =
  CliCheck.(write_stdout, publish_stdout, write_failure, format_failure)

let usage, clean_usage, build_usage, dump_usage, object_usage =
  Request.(usage, clean_usage, build_usage, dump_usage, object_usage)

let native_entry checked path =
  let module_name = Check.module_name ~path (Check.syntax checked) in
  let name = module_name ^ ".main" in
  let rec find id =
    if id < Check.Hir.first_definition then None
    else if String.equal (Check.Hir.global_name checked id) name then Some id
    else find (id - 1)
  in
  find (Check.Hir.global_count checked - 1)

let with_native_entry sources (input : CliCheck.input) use =
  let display = input.display in
  let* checked = CliCheck.check_source sources input in
  let* entry =
    match native_entry checked input.path with
    | Some entry -> Ok entry
    | None ->
        Error (CliCheck.Native_rejection (display, "expected a top-level main"))
  in
  use checked ~entry
  |> Result.map_error (function
       | Scalar.Limit reason -> resource_failure display reason
       | Scalar.Unsupported_entry reason ->
           CliCheck.Native_rejection (display, "cannot lower main: " ^ reason)
       | Scalar.Backend_error reason -> CliCheck.Internal reason)

module RuntimeJit = Runtime_jit

let native_value_text = function
  | RuntimeJit.Bool true -> "true\n"
  | RuntimeJit.Bool false -> "false\n"
  | RuntimeJit.Nat value -> string_of_int value ^ "\n"

module LosslessDump = Lossless_dump

(* A rejected parse still dumps its tokens, unless parsing ran out of
   resources. *)
let dump_lossless ~max_bytes ~max_dump_bytes
    ({ path; display; source } : CliCheck.input) =
  let tokens = Lex.scan_literate ~path ~max_bytes source in
  try
    match Check.parse tokens with
    | Ok parsed -> Ok (LosslessDump.render ~max_bytes:max_dump_bytes parsed)
    | Error failure ->
        let recovered_output =
          if failure.kind = Check.Resource then ""
          else LosslessDump.render_tokens ~max_bytes:max_dump_bytes tokens
        in
        Error (diagnostic_failure ~recovered_output display failure)
  with LosslessDump.Resource_exhausted _ ->
    Error (resource_failure display "lossless dump budget exhausted")

module HirDump = Hir_dump
module ClifDump = Clif_dump
module LowerUnary = Lower_unary
module NatJit = Nat_jit
module NatErased = Nat_erased

let dump_ir (sources : CliCheck.sources)
    ({ stage; unary; arena; max_dump_bytes } : Request.dump_request)
    (input : CliCheck.input) =
  match stage with
  | Lossless -> dump_lossless ~max_bytes:sources.max_bytes ~max_dump_bytes input
  | Hir ->
      let* checked = CliCheck.check_source sources input in
      HirDump.render ~max_bytes:max_dump_bytes checked
      |> Result.map_error (fun error ->
             resource_failure input.display (HirDump.error_message error))
  | Clif ->
      with_native_entry sources input
        (if unary then
           LowerUnary.dump ~front_end:NatErased.front_end ~arena
             ~max_bytes:max_dump_bytes
         else ClifDump.render ~max_bytes:max_dump_bytes)

(* Proof search steps and solved goals are shared by every file of one
   request. Checking steps are budgeted per module, as for [check]. *)
type search_budget = { mutable search : int; mutable goals : int }

let prove_source (sources : CliCheck.sources) search (input : CliCheck.input) =
  let display = input.display in
  let+ result =
    CliCheck.with_parsed_source sources input (fun ~library ~load syntax ->
        Prove.from_syntax ~library ~max_steps:sources.budget.steps
          ~path:input.path ~load ~max_search:search.search
          ~max_goals:search.goals syntax)
  in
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

let lint_tokens ({ mode; color } : CliCheck.presentation) ~display ~source
    tokens =
  let result = Lint.inspect tokens in
  List.iter
    (fun diagnostic ->
      Io.write Io.Stderr
        (Diag.render ~color mode (lint_diagnosis ~display ~source diagnostic)))
    result.diagnostics;
  if result.omitted <> 0 then (
    Io.write Io.Stderr
      (Printf.sprintf "%s: %d more diagnostics omitted\n" display result.omitted);
    Io.flush Io.Stderr);
  if Lint.clean result then Ok () else Error CliCheck.Lint_findings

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
  | None -> RuntimeJit.run checked ~entry
  | Some input ->
      Result.map
        (fun plan -> RuntimeJit.interpret plan input)
        (RuntimeJit.specialize ?vector checked ~entry ~argument:(Some input))

let boolean_lines outputs =
  String.concat ""
    (Array.to_list
       (Array.map (fun b -> if b = 0 then "false\n" else "true\n") outputs))

let run_naturals inputs arena checked ~entry =
  let* kind = NatJit.kind checked ~entry in
  let* program =
    NatJit.prepare ~front_end:NatErased.front_end ~arena checked ~entry
  in
  let+ outputs = NatJit.batch program inputs in
  match kind with
  | NatJit.Natural -> natural_lines outputs
  | NatJit.Boolean -> boolean_lines outputs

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
    let* kind = NatJit.kind checked ~entry in
    let+ object_ =
      LowerUnary.object_file ~front_end:NatErased.front_end ~arena ~max_bytes
        checked ~entry
    in
    let result_kind =
      match kind with
      | NatJit.Natural -> Lower.Nat_function
      | NatJit.Boolean -> Lower.Bool_function
    in
    { Lower.bytes = object_.bytes; result_kind; arena = object_.arena }
  else
    let* program = Lower.lower checked ~entry in
    Lower.object_file ~max_bytes program

let styled = function
  | Request.Auto -> Io.stderr_is_terminal ()
  | Always -> true
  | Never -> false

(* Formatting and linting need only lexically valid tokens. *)
let scan_lexically (sources : CliCheck.sources)
    ({ path; display; source } : CliCheck.input) =
  let tokens = Lex.scan_literate ~path ~max_bytes:sources.max_bytes source in
  match Check.lexical_diagnostic tokens with
  | None -> Ok tokens
  | Some diagnostic -> Error (diagnostic_failure display diagnostic)

let format_source sources input =
  let+ tokens = scan_lexically sources input in
  Io.write Io.Stdout (Fmt.render tokens)

let check_formatting sources (input : CliCheck.input) =
  let* tokens = scan_lexically sources input in
  if Fmt.plan tokens = [] then Ok ()
  else Error (CliCheck.Needs_formatting input.display)

let lint_source presentation sources (input : CliCheck.input) =
  let* tokens = scan_lexically sources input in
  lint_tokens presentation ~display:input.display ~source:input.source tokens

module JsEmit = Js_emit
module WasmEmit = Wasm_emit

let wasm_artifacts ~module_name ~output ~reject program =
  let lifted = Erase.lift program in
  let names = JsEmit.export_names lifted in
  let exports =
    List.filter_map
      (fun (export : Erase.export) ->
        List.find_opt (fun (_, agda) -> String.equal agda export.name) names
        |> Option.map (fun (name, _) -> (name, export.target)))
      (Erase.exports lifted)
  in
  let+ emitted =
    WasmEmit.emit ~mark_cli_artifact:true ~exports lifted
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
      trusted ^ JsEmit.generated_header ~module_name ^ emitted.glue );
    ( stem ^ ".d.mts",
      "// Generated by ag2o. Do not edit.\n\
       export declare function imports(exports: () => WebAssembly.Exports): \
       WebAssembly.Imports;\n\
       export declare function instantiate(bytes: BufferSource): \
       Promise<WebAssembly.Exports>;\n" );
  ]

(* The host-language bindings that the modules' pragmas declare. *)
let foreign_bindings ~backend modules =
  let+ parts =
    List.fold_left
      (fun parts (module_name, path, text) ->
        let* parts = parts in
        let+ part = Erase.foreign_pragmas ~backend ~module_name ~path text in
        part :: parts)
      (Ok []) modules
  in
  Erase.merge_foreign parts

let compile_web ~(web : Request.web) ~roots ~output sources
    ({ path; display; source } as input : CliCheck.input) =
  let imports = ref [] in
  let observe ~module_name ~path text =
    imports := (module_name, path, text) :: !imports
  in
  let* checked = CliCheck.check_source ~observe sources input in
  let module_name = Check.module_name ~path (Check.syntax checked) in
  let backend, language =
    match web with
    | Request.Wasm -> ("WASM", "WebAssembly")
    | Request.Js -> ("JS", "JavaScript")
  in
  let reject message =
    CliCheck.Native_rejection
      (display, "cannot compile to " ^ language ^ ": " ^ message)
  in
  let* foreign =
    foreign_bindings ~backend ((module_name, path, source) :: !imports)
    |> Result.map_error reject
  in
  let* program =
    Erase.lower ?roots ~foreign checked ~module_name |> Result.map_error reject
  in
  match web with
  | Request.Wasm -> wasm_artifacts ~module_name ~output ~reject program
  | Request.Js ->
      let emitted = JsEmit.emit ~module_name (Erase.lift program) in
      Ok
        [
          (output, emitted.javascript);
          (declaration_path output, emitted.declarations);
        ]

let output_failure output message =
  CliCheck.Io_failure (one_line output, message)

let execute ~reader ~(prepare_worker @ portable)
    ({ max_bytes; max_total_bytes; max_steps; includes; _ } as request :
      Request.request) =
  let use_libraries = request.use_libraries in
  let presentation : CliCheck.presentation =
    { mode = request.diagnostic_mode; color = styled request.color }
  in
  let sources : CliCheck.sources =
    {
      files = CliCheck.files_of_read ~use_libraries { read = Io.read };
      max_bytes;
      includes;
      budget = { steps = max_steps; bytes = max_total_bytes };
    }
  in
  let finish = CliCheck.finish presentation in
  let process run file = CliCheck.process sources run file |> finish in
  let process_inputs run files =
    CliCheck.process_inputs sources run files |> finish
  in
  (* Compile a checked main with [produce], and publish what it gives. *)
  let process_native produce ~publish file =
    process
      (fun input ->
        let* product = with_native_entry sources input produce in
        publish product)
      file
  in
  match request.command with
  | Check { files; jobs; options } ->
      let batch : CliCheck.batch =
        {
          max_bytes;
          max_total_bytes;
          max_steps;
          includes;
          use_libraries;
          options;
        }
      in
      CliCheck.run presentation batch sources ~reader ~prepare_worker ~jobs
        files
  | Format file -> process (format_source sources) file
  | Check_format files -> process_inputs (check_formatting sources) files
  | Lint files -> process_inputs (lint_source presentation sources) files
  | Prove { files; max_search } ->
      process_inputs
        (prove_source sources { search = max_search; goals = 64 })
        files
  | Run_naturals { file; inputs; arena } ->
      process_native (run_naturals inputs arena) ~publish:publish_stdout file
  | Run { file; argument; vector } ->
      process_native
        (run_main ~argument ~vector)
        ~publish:(fun value -> publish_stdout (native_value_text value))
        file
  | Build_object { file; unary; arena } ->
      process_native
        (host_object ~unary ~arena)
        ~publish:(fun object_file -> publish_stdout object_file.bytes)
        file
  | Build { file; output; unary; arena } ->
      process_native
        (host_object ~unary ~arena)
        ~publish:(fun object_file ->
          Io.link ~output object_file
          |> Result.map_error (output_failure output))
        file
  | Build_web { file; output; roots; web } ->
      process
        (fun input ->
          let* artifacts = compile_web ~web ~roots ~output sources input in
          Io.write_files artifacts |> Result.map_error (output_failure output))
        file
  | Dump (dump, file) ->
      process
        (fun input -> Result.map write_stdout (dump_ir sources dump input))
        file

(* Failures outside a request that chose a presentation. *)
let write_plain_failure failure =
  write_failure (format_failure { mode = Diag.Rich; color = false } failure)

let clean ~dry_run =
  match Io.clean ~dry_run with
  | Ok files ->
      List.iter (fun path -> write_stdout (one_line path ^ "\n")) files;
      0
  | Error error ->
      let failure =
        match error with
        | Io.Clean_limit -> CliCheck.Tooling_limit "clean"
        | Io.Clean_io message -> CliCheck.Io_failure ("clean", message)
      in
      write_plain_failure failure

let main ~reader ~(prepare_worker @ portable) arguments =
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
    if binary then Io.use_binary_streams ();
    Request.parse_request mode (after words) |> execute ~reader ~prepare_worker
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
  | [ _; "editor" ] | [ _; "editor"; ("--help" | "-h" | "help") ] ->
      print_line CliEditor.usage
  | _ :: "editor" :: _ -> CliEditor.run (after 2)
  | _ :: "lsp" :: _ ->
      let options = Request.parse_lsp (after 1) in
      Io.use_binary_streams ();
      Io.serve_lsp options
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
let chooses prefix parameters =
  List.exists
    (fun item -> String.starts_with ~prefix item)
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
  | Some parameters when chooses "o" parameters -> None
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

(* A minor collection stops every domain, and more workers bring the next one
   on sooner. The larger heap is four times the runtime default. *)
let crowded_minor_heap_words = 4 * 1024 * 1024

let worker_minor_heap ~workers ~runtime_parameters =
  match runtime_parameters with
  | Some parameters when chooses "s" parameters -> None
  | _ -> if workers > 16 then Some crowded_minor_heap_words else None

let run ?(prepare_worker @ portable = fun ~workers:_ -> ()) ~reader ~console
    arguments =
  Io.handle ~reader ~console (fun () ->
      let result =
        match main ~reader ~prepare_worker arguments with
        | status -> Ok status
        | exception Arg.Help message ->
            Io.write Io.Stdout message;
            Ok 0
        | exception Arg.Bad message -> Error (CliCheck.Usage message)
        | exception Sys_error message ->
            Error (CliCheck.Io_failure ("ag2o", message))
        | exception Json_rpc.Framing_error message ->
            Error (CliCheck.Protocol message)
        | exception error ->
            Error (CliCheck.Internal (Printexc.to_string error))
      in
      match result with
      | Ok status -> status
      | Error failure -> write_plain_failure failure)
