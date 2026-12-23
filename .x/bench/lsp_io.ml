type channel = {
  pid : int;
  send : Unix.file_descr;
  receive : Unix.file_descr;
  buffer : bytes;
  mutable position : int;
  mutable length : int;
}

let timeout = 10.
let deadline () = Unix.gettimeofday () +. timeout

let remaining until =
  let seconds = until -. Unix.gettimeofday () in
  if seconds <= 0. then failwith "LSP benchmark timed out";
  seconds

let rec transfer until readers writers operation =
  ignore (remaining until);
  match operation () with
  | result -> result
  | exception Unix.Unix_error (Unix.EINTR, _, _) ->
      ignore (remaining until);
      transfer until readers writers operation
  | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> (
      match Unix.select readers writers [] (remaining until) with
      | [], [], [] -> failwith "LSP benchmark timed out"
      | _ | (exception Unix.Unix_error (Unix.EINTR, _, _)) ->
          transfer until readers writers operation)

let send channel until frame =
  let rec write offset =
    if offset < String.length frame then (
      let sent =
        transfer until [] [ channel.send ] (fun () ->
            Unix.single_write_substring channel.send frame offset
              (String.length frame - offset))
      in
      if sent = 0 then failwith "LSP stopped reading";
      write (offset + sent))
  in
  write 0

let receive channel until =
  let module Rpc = Json_rpc in
  let available () =
    if channel.position = channel.length then (
      channel.position <- 0;
      channel.length <-
        transfer until [ channel.receive ] [] (fun () ->
            Unix.read channel.receive channel.buffer 0
              (Bytes.length channel.buffer)));
    channel.length - channel.position
  in
  let header_bytes = ref 0 in
  match
    Rpc.read_length (fun () ->
        if available () = 0 then raise End_of_file;
        let byte = Bytes.get channel.buffer channel.position in
        channel.position <- channel.position + 1;
        incr header_bytes;
        byte)
  with
  | None -> None
  | Some length ->
      let body = Bytes.create length in
      let rec copy offset =
        if offset < length then (
          let count = min (length - offset) (available ()) in
          if count = 0 then failwith "LSP closed with an incomplete frame";
          Bytes.blit channel.buffer channel.position body offset count;
          channel.position <- channel.position + count;
          copy (offset + count))
      in
      copy 0;
      Some (Bytes.unsafe_to_string body, !header_bytes + length)

let with_server ?(arguments = []) executable action =
  let descriptors = ref [] in
  let pipe () =
    let reader, writer = Unix.pipe ~cloexec:true () in
    descriptors := reader :: writer :: !descriptors;
    (reader, writer)
  in
  let close descriptor =
    descriptors := List.filter (( <> ) descriptor) !descriptors;
    Unix.close descriptor
  in
  let sigpipe = Sys.Safe.signal Sys.sigpipe Sys.Signal_ignore in
  Fun.protect
    ~finally:(fun () ->
      Sys.Safe.set_signal Sys.sigpipe sigpipe;
      List.iter Unix.close !descriptors)
    (fun () ->
      let input, send = pipe () in
      let receive, output = pipe () in
      let pid =
        Unix.create_process executable
          (Array.of_list (executable :: "lsp" :: arguments))
          input output Unix.stderr
      in
      let reaped = ref false in
      let rec wait flags =
        match Unix.waitpid flags pid with
        | result -> result
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait flags
      in
      Fun.protect
        ~finally:(fun () ->
          if not !reaped then (
            (try Unix.kill pid Sys.sigkill
             with Unix.Unix_error (Unix.ESRCH, _, _) -> ());
            ignore (wait [])))
        (fun () ->
          close input;
          close output;
          Unix.set_nonblock send;
          Unix.set_nonblock receive;
          let result =
            action
              {
                pid;
                send;
                receive;
                buffer = Bytes.create 65536;
                position = 0;
                length = 0;
              }
          in
          close send;
          let until = deadline () in
          let rec await () =
            match wait [ Unix.WNOHANG ] with
            | 0, _ ->
                ignore (Unix.select [] [] [] (min 0.001 (remaining until)));
                await ()
            | _, status ->
                reaped := true;
                if status <> Unix.WEXITED 0 then
                  failwith "LSP exited unsuccessfully"
          in
          await ();
          result))

let object_ = Json.object_
let str = Json.string
let int = Json.int

let frame body =
  let module Rpc = Json_rpc in
  let body = Json.render body in
  Rpc.frame_header (String.length body) ^ body

let request id method_ fields =
  frame
    (object_
       [
         ("jsonrpc", str "2.0");
         ("id", int id);
         ("method", str method_);
         ("params", object_ fields);
       ])

let notify method_ fields =
  let module Rpc = Json_rpc in
  frame (Rpc.notification ~method_ (object_ fields))

let exchange channel frame =
  let until = deadline () in
  send channel until frame;
  match receive channel until with
  | Some response -> response
  | None -> failwith "LSP closed before replying"

let unexpected label body =
  failwith
    (label ^ ": unexpected LSP reply "
    ^ String.sub body 0 (min 256 (String.length body)))

let expect condition label body = if not condition then unexpected label body

let diagnostics uri version body =
  let reply = Json.parse body in
  let field = Json.member reply in
  let params = Option.value (field "params") ~default:Json.null in
  expect
    (field "method" = Some (str "textDocument/publishDiagnostics")
    && Json.member params "uri" = Some (str uri)
    && Json.member params "version" = Some (int version)
    && Json.member params "diagnostics" = Some (Json.array []))
    "diagnostics" body

let result id body =
  let reply = Json.parse body in
  match Json.member reply "result" with
  | Some value when Json.member reply "id" = Some (int id) -> value
  | _ -> unexpected "request" body

let uri path =
  let encoded = Buffer.create (String.length path + 7) in
  Buffer.add_string encoded "file://";
  String.iter
    (function
      | ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '/' | '-' | '.' | '_' | '~') as
        c ->
          Buffer.add_char encoded c
      | c -> Printf.bprintf encoded "%%%02X" (Char.code c))
    path;
  Buffer.contents encoded

let document uri fields = ("textDocument", object_ (("uri", str uri) :: fields))

let open_document channel uri source =
  let frame =
    notify "textDocument/didOpen"
      [
        document uri
          [
            ("version", int 1); ("languageId", str "agda"); ("text", str source);
          ];
      ]
  in
  diagnostics uri 1 (fst (exchange channel frame))

let change uri version fields =
  notify "textDocument/didChange"
    [
      document uri [ ("version", int version) ];
      ("contentChanges", Json.array [ object_ fields ]);
    ]

let replace uri version source = change uri version [ ("text", str source) ]

type backing = Disk | Overlay
type edit_mode = Whole | Range

type workload =
  | Stdio of int
  | Edit of edit_mode
  | Outline
  | Imports of backing

let workloads =
  [
    ("stdio_4k", Stdio 4096);
    ("stdio_256k", Stdio (256 * 1024));
    ("edit_full_256k", Edit Whole);
    ("edit_range_256k", Edit Range);
    ("outline_512", Outline);
    ("imports_disk", Imports Disk);
    ("imports_overlay", Imports Overlay);
  ]

let pad source bytes =
  source ^ "-- " ^ String.make (bytes - String.length source - 4) 'x' ^ "\n"

let import_count = 8
let import_bytes = 8192
let main_source = "module Main where\nU : Set₁\nU = Set\n"

(* Each workload opens its documents, and returns how many files the server
   reads from the disk and, for a version, the edit or request to send with
   the check of its answer. *)

let prepare_stdio channel root bytes =
  let source = pad main_source bytes in
  open_document channel root source;
  (0, fun version -> (replace root version source, diagnostics root version))

let prepare_edit channel root mode =
  let prefix = main_source ^ "-- " in
  let tail = String.make ((256 * 1024) - String.length prefix - 2) 'x' ^ "\n" in
  let source marker = prefix ^ marker ^ tail in
  open_document channel root (source "x");
  let position column =
    object_ [ ("line", int 3); ("character", int column) ]
  in
  let range = object_ [ ("start", position 3); ("end", position 4) ] in
  let fields marker =
    match mode with
    | Whole -> [ ("text", str (source marker)) ]
    | Range -> [ ("text", str marker); ("range", range) ]
  in
  let first = fields "a" and second = fields "b" in
  ( 0,
    fun version ->
      let fields = if version mod 2 = 0 then first else second in
      (change root version fields, diagnostics root version) )

let prepare_outline channel root =
  let count = 512 in
  let name index = "decl" ^ string_of_int index in
  let source = Buffer.create 16384 in
  Buffer.add_string source "module Main where\n";
  for index = 0 to count - 1 do
    Printf.bprintf source "%s : Set₁\n%s = Set\n" (name index) (name index)
  done;
  open_document channel root (Buffer.contents source);
  let expected = List.init count (fun index -> Some (str (name index))) in
  let check id body =
    let names =
      match result id body with
      | Json.Array values ->
          List.map (fun value -> Json.member value "name") values
      | _ -> []
    in
    expect (names = expected) "outline" body
  in
  ( 0,
    fun id ->
      (request id "textDocument/documentSymbol" [ document root [] ], check id)
  )

(* A chain of modules, each importing the next. *)
let prepare_imports channel path root backing =
  for index = import_count - 1 downto 0 do
    let name = "Lib" ^ string_of_int index in
    let module_path = path (name ^ ".agda") in
    let declarations =
      if index = import_count - 1 then "T : Set₁\nT = Set\n"
      else Printf.sprintf "open import Lib%d public\n" (index + 1)
    in
    let source =
      pad ("module " ^ name ^ " where\n" ^ declarations) import_bytes
    in
    match backing with
    | Disk ->
        Out_channel.with_open_bin module_path (fun out ->
            output_string out source)
    | Overlay -> open_document channel (uri module_path) source
  done;
  let source = "module Main where\nopen import Lib0\nU : Set₁\nU = T\n" in
  open_document channel root source;
  let reads = match backing with Disk -> import_count | Overlay -> 0 in
  ( reads,
    fun version ->
      let edit = source ^ if version mod 2 = 0 then "-- a\n" else "-- b\n" in
      (replace root version edit, diagnostics root version) )

let prepare channel path workload =
  let root = uri (path "Main.agda") in
  match workload with
  | Stdio bytes -> prepare_stdio channel root bytes
  | Edit mode -> prepare_edit channel root mode
  | Outline -> prepare_outline channel root
  | Imports backing -> prepare_imports channel path root backing

let sample executable ~runs ~warmup (name, workload) =
  Exec.with_directory (fun directory ->
      let path = Filename.concat (Unix.realpath directory) in
      with_server executable (fun channel ->
          let response, _ =
            exchange channel
              (request 0 "initialize" [ ("capabilities", object_ []) ])
          in
          expect
            (Option.is_some (Json.member (result 0 response) "capabilities"))
            "initialize" response;
          let expected_disk_imports, operation =
            prepare channel path workload
          in
          let rows = ref [] in
          for index = 1 - warmup to runs do
            let frame, validate = operation (index + warmup + 1) in
            let measurement =
              Bench.measure ~iterations:1 (fun _ -> exchange channel frame)
            in
            let response, response_bytes = measurement.result in
            validate response;
            if index > 0 then
              rows :=
                Printf.sprintf "%s,%d,%Ld,%d,%d,%d,%d" name index
                  measurement.wall_ns (String.length frame) response_bytes
                  expected_disk_imports
                  (expected_disk_imports * import_bytes)
                :: !rows
          done;
          let shutdown, _ = exchange channel (request 1 "shutdown" []) in
          expect (result 1 shutdown = Json.null) "shutdown" shutdown;
          let until = deadline () in
          send channel until (notify "exit" []);
          if Option.is_some (receive channel until) then
            failwith "unexpected LSP frame after shutdown";
          List.rev !rows))

let main executable arguments =
  let runs = ref 50 and warmup = ref 5 and name = ref None in
  let set label minimum destination value =
    if value < minimum || value > 5000 then
      raise
        (Arg.Bad (Printf.sprintf "%s must be between %d and 5000" label minimum));
    destination := value
  in
  let select selected =
    if Option.is_some !name then
      raise (Arg.Bad "expected at most one LSP workload");
    name := Some selected
  in
  let usage =
    "Usage: performance bench-lsp AG2O [WORKLOAD] [--runs N] [--warmup N]"
  in
  Arg.parse_argv ~current:(ref 0)
    (Array.of_list ("bench-lsp" :: arguments))
    [
      ("--runs", Arg.Int (set "runs" 1 runs), " Number of measured round trips");
      ( "--warmup",
        Arg.Int (set "warmup" 0 warmup),
        " Number of discarded round trips" );
    ]
    select usage;
  let selected =
    match !name with
    | None -> workloads
    | Some name -> (
        match List.assoc_opt name workloads with
        | Some workload -> [ (name, workload) ]
        | None -> raise (Arg.Bad ("unknown LSP workload: " ^ name)))
  in
  let rows =
    List.concat_map (sample executable ~runs:!runs ~warmup:!warmup) selected
  in
  print_endline
    "workload,sample,wall_ns,request_bytes,response_bytes,expected_disk_imports,expected_disk_bytes";
  List.iter print_endline rows
