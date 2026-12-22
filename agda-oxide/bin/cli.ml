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

let with_native_entry ~path ~display ~check source use =
  let* checked = check source in
  let* entry =
    match native_entry checked path with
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
let dump_lossless ~path ~display ~max_bytes ~max_dump_bytes source =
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
module NatJit = Nat_jit
module NatErased = Nat_erased

let dump_ir ~path ~display ~max_bytes ~check
    ({ stage; unary; arena; max_dump_bytes } : Request.dump_request) source =
  let dump_resource message = Error (resource_failure display message) in
  match stage with
  | Lossless -> dump_lossless ~path ~display ~max_bytes ~max_dump_bytes source
  | Hir -> (
      let* checked = check source in
      match HirDump.render ~max_bytes:max_dump_bytes checked with
      | Ok text -> Ok text
      | Error error -> dump_resource (HirDump.error_message error))
  | Clif ->
      with_native_entry ~path ~display ~check source
        (if unary then
           NatJit.dump ~front_end:NatErased.front_end ~arena
             ~max_bytes:max_dump_bytes
         else ClifDump.render ~max_bytes:max_dump_bytes)

(* Proof search steps and solved goals are shared by every file of one
   request. Checking steps are budgeted per module, as for [check]. *)
type search_budget = { mutable search : int; mutable goals : int }

let prove_source ~files ~max_bytes ~includes budget search ~path ~display source
    =
  let+ result =
    CliCheck.with_parsed_source ~files ~max_bytes ~includes budget ~path
      ~display source (fun ~library ~load syntax ->
        Prove.from_syntax ~library ~max_steps:budget.steps ~path ~load
          ~max_search:search.search ~max_goals:search.goals syntax)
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

let lint_source ~mode ~color ~display ~source tokens =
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
      NatJit.object_file ~front_end:NatErased.front_end ~arena ~max_bytes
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
    if Fmt.plan tokens = [] then Ok ()
    else Error (CliCheck.Needs_formatting display)
  else (
    Io.write Io.Stdout (Fmt.render tokens);
    Ok ())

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

let compile_web ~wasm ~roots ~output ~files ~max_bytes ~includes budget ~path
    ~display source =
  let imports = ref [] in
  let observe ~module_name ~path text =
    imports := (module_name, path, text) :: !imports
  in
  let* checked =
    CliCheck.check_source ~observe ~files ~max_bytes ~includes budget ~path
      ~display source
  in
  let module_name = Check.module_name ~path (Check.syntax checked) in
  let backend, language =
    if wasm then ("WASM", "WebAssembly") else ("JS", "JavaScript")
  in
  let reject message =
    CliCheck.Native_rejection
      (display, "cannot compile to " ^ language ^ ": " ^ message)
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
    let emitted = JsEmit.emit ~module_name (Erase.lift program) in
    Ok
      [
        (output, emitted.javascript);
        (declaration_path output, emitted.declarations);
      ]

let execute ~reader
    ({
       command;
       max_bytes;
       max_total_bytes;
       max_steps;
       includes;
       use_libraries;
       diagnostic_mode;
       color;
     } :
      Request.request) =
  let color = styled color in
  let budget : CliCheck.budget =
    { steps = max_steps; bytes = max_total_bytes }
  in
  let reads = CliCheck.files_of_read ~use_libraries { read = Io.read } in
  let check ~path ~display =
    CliCheck.check_source ~files:reads ~max_bytes ~includes budget ~path
      ~display
  in
  let process = CliCheck.process ~max_bytes budget in
  let process_inputs = CliCheck.process_inputs ~max_bytes budget in
  let format ~check ~path ~display source =
    format_source ~path ~max_bytes ~check ~display source
  in
  let finish = CliCheck.finish ~mode:diagnostic_mode ~color in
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
  | Check { files; jobs; safe; rewriting; eval_mode } ->
      CliCheck.run ~reader ~reads ~use_libraries ~mode:diagnostic_mode ~color
        ~jobs ~max_bytes ~max_total_bytes ~max_steps ~includes ~safe ~rewriting
        ~eval_mode budget files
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
          Io.link ~output object_file
          |> Result.map_error (fun message ->
                 CliCheck.Io_failure (one_line output, message)))
        file
  | Build_web { file; output; roots; wasm } ->
      process
        (fun ~path ~display source ->
          let* artifacts =
            compile_web ~wasm ~roots ~output ~files:reads ~max_bytes ~includes
              budget ~path ~display source
          in
          Io.write_files artifacts
          |> Result.map_error (fun message ->
                 CliCheck.Io_failure (one_line output, message)))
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
      write_failure (format_failure ~mode:Diag.Rich ~color:false failure)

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
    if binary then Io.use_binary_streams ();
    Request.parse_request mode (after words) |> execute ~reader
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
  Io.handle ~reader ~console (fun () ->
      let result =
        match main ~reader arguments with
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
      | Error failure ->
          write_failure (format_failure ~mode:Diag.Rich ~color:false failure))
