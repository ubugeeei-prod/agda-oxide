(* Replay an editing session on a real file through [ag2o lsp] and time what
   an editor waits for: startup, the first check, the diagnostics after each
   keystroke, hover, symbols and semantic tokens, with the server's resident
   memory. Every exchange goes through the stdio transport an editor uses. *)

module LspIo = Lsp_io

type options = {
  file : string;
  includes : string list;
  runs : int;
  warmup : int;
  timeout : float;
}

type row = { metric : string; sample : int; wall_ns : int64; detail : int }

let object_, str, int = LspIo.(object_, str, int)

let parse body =
  Json.parse ~max_bytes:(256 * 1024 * 1024) ~max_nodes:max_int body

let field value name = Json.member value name

let integer value =
  match Option.bind value Json.integer with
  | Some number -> number
  | None -> failwith "LSP session: expected an integer"

(* {1 Exchanges}

   The server publishes diagnostics for a document version once it has
   checked it and answers requests in order. A reply can follow the
   diagnostics of an edit sent before its request, so the latest published
   version is recorded whatever the reader awaits. *)

type session = {
  channel : LspIo.channel;
  options : options;
  uri : string;
  mutable version : int;
  mutable next_id : int;
  mutable published : int * int;
      (** The latest version published for the document and its diagnostic
          count. *)
}

let until session = Unix.gettimeofday () +. session.options.timeout

let published session message =
  let params = Option.value (field message "params") ~default:Json.null in
  if
    field message "method" = Some (str "textDocument/publishDiagnostics")
    && field params "uri" = Some (str session.uri)
  then
    match field params "diagnostics" with
    | Some (Json.Array values) ->
        session.published <-
          (integer (field params "version"), List.length values);
        true
    | _ -> failwith "LSP session: diagnostics without an array"
  else false

(* Read until [accept] answers, after recording each published version. *)
let await session ?(publishes = ref 0) accept =
  let deadline = until session in
  let rec loop () =
    match LspIo.receive session.channel deadline with
    | None -> failwith "LSP session: the server closed its output"
    | Some (body, _) -> (
        let message = parse body in
        if published session message then incr publishes;
        match accept message with Some result -> result | None -> loop ())
  in
  loop ()

let send session frame = LspIo.send session.channel (until session) frame

let request session method_ fields =
  let id = session.next_id in
  session.next_id <- id + 1;
  send session (LspIo.request id method_ fields);
  id

let reply_to id message =
  if field message "id" = Some (int id) then
    match (field message "result", field message "error") with
    | Some result, _ -> Some result
    | None, Some error ->
        failwith ("LSP session: request failed: " ^ Json.render error)
    | None, None -> failwith "LSP session: reply without a result"
  else None

let call session method_ fields =
  let id = request session method_ fields in
  await session (reply_to id)

let document session = LspIo.document session.uri []

let position line character =
  object_ [ ("line", int line); ("character", int character) ]

(* Send one ranged change and return the new version. *)
let change session ~start ~stop text =
  session.version <- session.version + 1;
  let range = object_ [ ("start", start); ("end", stop) ] in
  send session
    (LspIo.change session.uri session.version
       [ ("range", range); ("text", str text) ]);
  session.version

(* The diagnostic count once [version] or a later one is published. *)
let settle session version =
  let reached () =
    let published, count = session.published in
    if published >= version then Some count else None
  in
  match reached () with
  | Some count -> count
  | None -> await session (fun _ -> reached ())

(* {1 Memory}

   Linux reports the server's resident and peak resident set in kibibytes.
   Elsewhere both read as -1. *)

let memory session =
  let path = Printf.sprintf "/proc/%d/status" session.channel.LspIo.pid in
  let read key =
    match In_channel.with_open_text path In_channel.input_all with
    | text ->
        String.split_on_char '\n' text
        |> List.find_map (fun line ->
               match String.split_on_char ':' line with
               | [ name; value ] when String.equal name key ->
                   Scanf.sscanf_opt (String.trim value) "%d kB" Fun.id
               | _ -> None)
        |> Option.value ~default:(-1)
    | exception Sys_error _ -> -1
  in
  (read "VmRSS", read "VmHWM")

(* {1 Positions}

   Line and UTF-16 column of the end of the text, and of the end of each
   character typed after it. *)

let utf16_units byte =
  let code = Char.code byte in
  if code < 0x80 || code >= 0xc0 then if code >= 0xf0 then 2 else 1 else 0

let end_position text =
  let line = ref 0 and column = ref 0 in
  String.iter
    (fun byte ->
      if byte = '\n' then (
        incr line;
        column := 0)
      else column := !column + utf16_units byte)
    text;
  (!line, !column)

(* The UTF-8 characters of [text], each as a string. *)
let characters text =
  let rec split index acc =
    if index >= String.length text then List.rev acc
    else
      let code = Char.code text.[index] in
      let width =
        if code < 0x80 then 1
        else if code < 0xe0 then 2
        else if code < 0xf0 then 3
        else 4
      in
      split (index + width) (String.sub text index width :: acc)
  in
  split 0 []

(* The name positions of up to [count] declarations spread over the
   document, from its flat outline. *)
let symbol_positions session ~count =
  match call session "textDocument/documentSymbol" [ document session ] with
  | Json.Array symbols ->
      let starts =
        List.filter_map
          (fun symbol ->
            Option.bind (field symbol "location") (fun location ->
                Option.bind (field location "range") (fun range ->
                    field range "start")))
          symbols
        |> Array.of_list
      in
      let total = Array.length starts in
      if total = 0 then [||]
      else
        Array.init (min count total) (fun index ->
            let start = starts.(index * total / min count total) in
            (integer (field start "line"), integer (field start "character")))
  | _ -> [||]

(* {1 Scenarios}

   Each operation takes one sample: the time of the exchange it measures and
   a detail about its result. An edit is undone before the operation ends. *)

let timed operation =
  let measured = Bench.measure ~iterations:1 (fun _ -> operation ()) in
  (measured.wall_ns, measured.result)

let open_document session source =
  timed (fun () ->
      send session
        (LspIo.notify "textDocument/didOpen"
           [
             LspIo.document session.uri
               [
                 ("version", int 1);
                 ("languageId", str "agda");
                 ("text", str source);
               ];
           ]);
      settle session 1)

(* A blank line keeps the meaning and changes the bytes: the whole cost of
   a recheck. The removal is sent in the timed part and settles after it. *)
let insert_blank_line session line () =
  let start = position line 0 in
  let wall_ns, (diagnostics, removed) =
    timed (fun () ->
        let inserted = change session ~start ~stop:start "\n" in
        let diagnostics = settle session inserted in
        let removed = change session ~start ~stop:(position (line + 1) 0) "" in
        (diagnostics, removed))
  in
  ignore (settle session removed);
  (wall_ns, diagnostics)

let typed_declaration = characters "\nag2oBench : Set₁\nag2oBench = Set\n"

(* Type a declaration one character at a time from the given position: the
   mean time until each character's diagnostics. *)
let type_declaration session (first_line, first_column) () =
  let line = ref first_line and column = ref first_column in
  let total = ref 0L and diagnostics = ref 0 in
  List.iter
    (fun character ->
      let at = position !line !column in
      let wall_ns, count =
        timed (fun () ->
            settle session (change session ~start:at ~stop:at character))
      in
      total := Int64.add !total wall_ns;
      diagnostics := count;
      if character = "\n" then (
        incr line;
        column := 0)
      else column := !column + utf16_units character.[0])
    typed_declaration;
  let stop = position !line !column in
  ignore
    (settle session
       (change session ~start:(position first_line first_column) ~stop ""));
  (Int64.div !total (Int64.of_int (List.length typed_declaration)), !diagnostics)

(* Eight keystrokes sent without waiting: the time until the last version's
   diagnostics, and how many versions were published. *)
let type_burst session (line, first_column) () =
  let publishes = ref 0 in
  let comment = characters "-- burst" in
  let start = position line first_column in
  let wall_ns, () =
    timed (fun () ->
        let column = ref first_column in
        let version = ref 0 in
        List.iter
          (fun character ->
            let at = position line !column in
            version := change session ~start:at ~stop:at character;
            column := !column + 1)
          comment;
        ignore
          (await session ~publishes (fun _ ->
               if fst session.published >= !version then Some () else None)))
  in
  let stop = position line (first_column + List.length comment) in
  ignore (settle session (change session ~start ~stop ""));
  (wall_ns, !publishes)

let hover session (line, character) =
  ignore
    (call session "textDocument/hover"
       [ document session; ("position", position line character) ])

(* The second of two hovers on a name. *)
let hover_again session name =
  hover session name;
  timed (fun () ->
      hover session name;
      0)

(* A hover right after a blank line is inserted at [edited]: what an editor
   waits for while the server checks the new version. *)
let edit_then_hover session ~edited (line, character) () =
  let start = position edited 0 in
  let wall_ns, version =
    timed (fun () ->
        let version = change session ~start ~stop:start "\n" in
        hover session ((if line >= edited then line + 1 else line), character);
        version)
  in
  ignore (settle session version);
  ignore
    (settle session (change session ~start ~stop:(position (edited + 1) 0) ""));
  (wall_ns, 0)

let count_symbols session () =
  timed (fun () ->
      match call session "textDocument/documentSymbol" [ document session ] with
      | Json.Array symbols -> List.length symbols
      | _ -> 0)

(* The protocol encodes a token as five integers. *)
let count_semantic_tokens session () =
  timed (fun () ->
      let reply =
        call session "textDocument/semanticTokens/full" [ document session ]
      in
      match field reply "data" with
      | Some (Json.Array data) -> List.length data / 5
      | _ -> 0)

(* Run every scenario on one open document. Warmup samples are numbered up to
   zero and leave no row. *)
let replay session source rows =
  let options = session.options in
  let record metric sample (wall_ns, detail) =
    if sample > 0 then rows := { metric; sample; wall_ns; detail } :: !rows
  in
  let record_memory metric kibibytes = record metric 1 (0L, kibibytes) in
  let repeat metric operation =
    for sample = 1 - options.warmup to options.runs do
      record metric sample (operation ())
    done
  in
  record_memory "rss_idle_kib" (fst (memory session));
  record "open" 1 (open_document session source);
  record_memory "rss_open_kib" (fst (memory session));
  let names = symbol_positions session ~count:16 in
  let middle =
    if Array.length names = 0 then 0 else fst names.(Array.length names / 2)
  in
  let ((last_line, _) as last) = end_position source in
  repeat "keystroke_end" (insert_blank_line session last_line);
  repeat "keystroke_middle" (insert_blank_line session middle);
  repeat "typing_end" (type_declaration session last);
  repeat "burst_end" (type_burst session last);
  Array.iteri
    (fun index name -> record "hover" (index + 1) (hover_again session name))
    names;
  if Array.length names > 0 then
    repeat "edit_then_hover" (edit_then_hover session ~edited:middle names.(0));
  repeat "symbols" (count_symbols session);
  repeat "semantic_tokens" (count_semantic_tokens session);
  let resident, peak = memory session in
  record_memory "rss_final_kib" resident;
  record_memory "rss_peak_kib" peak

let arguments options =
  List.concat_map (fun directory -> [ "--include"; directory ]) options.includes

let initialize session =
  ignore (call session "initialize" [ ("capabilities", object_ []) ]);
  send session (LspIo.notify "initialized" [])

let shutdown session =
  ignore (call session "shutdown" []);
  send session (LspIo.notify "exit" [])

let with_session executable options action =
  LspIo.with_server ~arguments:(arguments options) executable (fun channel ->
      let session =
        {
          channel;
          options;
          uri = LspIo.uri (Unix.realpath options.file);
          version = 1;
          next_id = 1;
          published = (0, 0);
        }
      in
      let result = action session in
      shutdown session;
      result)

let measure executable options =
  let source = In_channel.with_open_bin options.file In_channel.input_all in
  let rows = ref [] in
  (* Startup: from spawning the server to its initialize reply. *)
  for sample = 1 - options.warmup to options.runs do
    let wall_ns, () =
      timed (fun () ->
          with_session executable options (fun session -> initialize session))
    in
    if sample > 0 then
      rows := { metric = "startup"; sample; wall_ns; detail = 0 } :: !rows
  done;
  with_session executable options (fun session ->
      initialize session;
      replay session source rows);
  List.rev !rows

(* {1 Report} *)

let percentile sorted fraction =
  let count = Array.length sorted in
  sorted.(min (count - 1) (int_of_float (fraction *. float_of_int count)))

let summarize rows =
  let metrics =
    List.sort_uniq compare (List.map (fun row -> row.metric) rows)
  in
  List.map
    (fun metric ->
      let selected = List.filter (fun row -> row.metric = metric) rows in
      let times = Array.of_list (List.map (fun row -> row.wall_ns) selected) in
      Array.sort Int64.compare times;
      let details = Array.of_list (List.map (fun row -> row.detail) selected) in
      Array.sort Int.compare details;
      let ms value = Int64.to_float value /. 1e6 in
      Printf.sprintf "%s,%d,%.3f,%.3f,%.3f,%d" metric (Array.length times)
        (ms (percentile times 0.5))
        (ms (percentile times 0.9))
        (ms times.(Array.length times - 1))
        (percentile details 0.5))
    metrics

let main executable arguments =
  let runs = ref 20 and warmup = ref 2 and timeout = ref 300. in
  let includes = ref [] and file = ref None and summary = ref false in
  let set label destination value =
    if value < 0 || value > 5000 then
      raise (Arg.Bad (label ^ " must be between 0 and 5000"));
    destination := value
  in
  let usage =
    "Usage: performance bench-lsp-session AG2O FILE [--include DIR]... [--runs \
     N] [--warmup N] [--timeout SECONDS] [--summary]"
  in
  Arg.parse_argv ~current:(ref 0)
    (Array.of_list ("bench-lsp-session" :: arguments))
    [
      ( "--include",
        Arg.String (fun directory -> includes := directory :: !includes),
        " An import directory for the server" );
      ("--runs", Arg.Int (set "runs" runs), " Measured samples per metric");
      ("--warmup", Arg.Int (set "warmup" warmup), " Discarded samples");
      ( "--timeout",
        Arg.Float (fun seconds -> timeout := seconds),
        " Seconds to wait for each reply" );
      ("--summary", Arg.Set summary, " Print medians instead of samples");
    ]
    (fun path ->
      if Option.is_some !file then raise (Arg.Bad "expected one file");
      file := Some path)
    usage;
  let file =
    match !file with Some file -> file | None -> raise (Arg.Bad usage)
  in
  if !runs < 1 then raise (Arg.Bad "runs must be positive");
  let options =
    {
      file;
      includes = List.rev_map Unix.realpath !includes;
      runs = !runs;
      warmup = !warmup;
      timeout = !timeout;
    }
  in
  let rows = measure executable options in
  if !summary then (
    print_endline "metric,count,median_ms,p90_ms,max_ms,median_detail";
    List.iter print_endline (summarize rows))
  else (
    print_endline "metric,sample,wall_ns,detail";
    List.iter
      (fun row ->
        Printf.printf "%s,%d,%Ld,%d\n" row.metric row.sample row.wall_ns
          row.detail)
      rows)
