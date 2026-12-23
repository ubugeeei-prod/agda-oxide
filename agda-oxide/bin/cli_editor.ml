module Io = Cli_io
module Paths = Editor_setup.Host_paths
module Plan = Editor_setup.Setup_plan
module Manifest = Editor_setup.Install_manifest
module Assets = Editor_assets
module Copy = Editor_setup.Example_copy
module Host = Cli_editor_host

let ( let* ) = Result.bind
let variable, entry, files, detected = Host.(variable, entry, files, detected)

let found_commands, server_path, process =
  Host.(found_commands, server_path, process)

let usage =
  "Usage: ag2o editor setup [EDITOR...|all] [--dry-run] [--print] [--force]\n\
  \       ag2o editor update [--dry-run]\n\
  \       ag2o editor status [EDITOR...]\n\
  \       ag2o editor doctor [EDITOR...]\n\
  \       ag2o editor uninstall EDITOR...|all [--dry-run]\n\
  \       ag2o editor list\n\
  \       ag2o editor examples DIR [--dry-run] [--force]\n\n\
   Editors: vscode, neovim, emacs, helix, zed. Without an editor, setup\n\
   configures every editor found on this machine. examples copies the\n\
   interactive proving examples into DIR. Common options:\n\
  \  --prefix DIR     Treat DIR as the home directory and run no editor command\n\
  \  --server PATH    Configure editors to run PATH instead of this executable\n\
  \  --color WHEN     Color the report: auto, always or never"

(* {1 Requests} *)

type color = Auto | Always | Never
type command = Setup | Update | Status | Doctor | Uninstall | List | Examples

type request = {
  command : command;
  editors : Paths.editor list;  (** Empty: every detected or installed one. *)
  dry_run : bool;
  print : bool;
  force : bool;
  prefix : string option;
  server : string option;
  color : color;
  directory : string option;  (** Where [examples] copies the examples. *)
}

let refuse_usage () = raise (Arg.Bad usage)

let command_of_name = function
  | "setup" -> Setup
  | "update" -> Update
  | "status" -> Status
  | "doctor" -> Doctor
  | "uninstall" -> Uninstall
  | "list" -> List
  | "examples" -> Examples
  | _ -> refuse_usage ()

(* Read the words after the command. Editors are collected newest first. *)
let rec parse_options request = function
  | [] -> { request with editors = List.rev request.editors }
  | "--dry-run" :: rest -> parse_options { request with dry_run = true } rest
  | "--print" :: rest -> parse_options { request with print = true } rest
  | "--force" :: rest -> parse_options { request with force = true } rest
  | "--prefix" :: directory :: rest when directory <> "" ->
      parse_options { request with prefix = Some directory } rest
  | "--server" :: path :: rest when path <> "" ->
      parse_options { request with server = Some path } rest
  | "--color" :: "auto" :: rest ->
      parse_options { request with color = Auto } rest
  | "--color" :: "always" :: rest ->
      parse_options { request with color = Always } rest
  | "--color" :: "never" :: rest ->
      parse_options { request with color = Never } rest
  | directory :: rest
    when request.command = Examples && request.directory = None
         && directory <> ""
         && directory.[0] <> '-' ->
      parse_options { request with directory = Some directory } rest
  | "all" :: rest ->
      parse_options { request with editors = List.rev Paths.editors } rest
  | name :: rest -> (
      match Paths.editor_of_name name with
      | Some editor when not (List.mem editor request.editors) ->
          parse_options
            { request with editors = editor :: request.editors }
            rest
      | Some _ -> parse_options request rest
      | None -> refuse_usage ())

let parse arguments =
  if List.exists (fun word -> List.mem word [ "--help"; "-h" ]) arguments then
    raise (Arg.Help (usage ^ "\n"));
  let command, options =
    match arguments with
    | name :: options -> (command_of_name name, options)
    | [] -> refuse_usage ()
  in
  let request =
    parse_options
      {
        command;
        editors = [];
        dry_run = false;
        print = false;
        force = false;
        prefix = None;
        server = None;
        color = Auto;
        directory = None;
      }
      options
  in
  match request with
  | { command = Uninstall; editors = []; _ }
  | { command = Update | List | Examples; editors = _ :: _; _ }
  | { command = Examples; directory = None; _ } ->
      refuse_usage ()
  | _ -> request

(* {1 Reports} *)

type style = { color : bool; home : string }

let paint style code text =
  if style.color then "\027[" ^ code ^ "m" ^ text ^ "\027[0m" else text

let bold style = paint style "1"
let green style = paint style "32"
let yellow style = paint style "33"
let red style = paint style "31"
let dim style = paint style "2"
let out text = Io.write Io.Stdout text
let line text = out (text ^ "\n")

let shown style path =
  if style.home <> "" && String.starts_with ~prefix:style.home path then
    "~"
    ^ String.sub path (String.length style.home)
        (String.length path - String.length style.home)
  else path

let symbol style : Plan.change -> string = function
  | Write { before = None; _ } -> green style "+"
  | Write _ -> yellow style "~"
  | Delete _ | Prune _ -> red style "-"
  | Run _ -> paint style "36" ">"

let describe style change = Plan.describe ~shown:(shown style) change
let title style editor = bold style (Paths.editor_title editor)
let report_failure style message = line ("  " ^ red style "x " ^ message)

let report_problems style (plan : Plan.plan) =
  List.iter (report_failure style) plan.problems;
  List.iter
    (fun warning -> line ("  " ^ yellow style "! " ^ warning))
    plan.warnings

let show_diff style (change : Plan.change) =
  match change with
  | Write { before = Some before; after; path; _ }
    when not (String.ends_with ~suffix:".manifest" path) ->
      List.iter
        (fun text ->
          let colored =
            if String.starts_with ~prefix:"+" text then green style text
            else red style text
          in
          line ("      " ^ colored))
        (Plan.diff ~before ~after)
  | Write _ | Delete _ | Prune _ | Run _ -> ()

(* {1 Commands} *)

type context = {
  request : request;
  paths : Paths.t;
  server : string;
  style : style;
}

let assets : Plan.assets = { digest = Assets.digest; files = Assets.files }
let short_digest digest = String.sub digest 0 (min 12 (String.length digest))

let installed context editor =
  match Plan.installed context.paths files editor with
  | Ok manifest -> manifest
  | Error _ -> None

(* A prefix stages files only: no editor command may reach the real
   installation. *)
let editor_commands context editor =
  if context.request.prefix <> None then []
  else List.map fst (found_commands context.paths editor)

type outcome = Changed | Unchanged | Planned | Refused | Failed

let indent text =
  String.split_on_char '\n' text
  |> List.map (fun text -> if text = "" then "" else "    " ^ text)
  |> String.concat "\n"

let print_snippet style (path, text) =
  line ("  " ^ dim style (shown style path));
  out (indent text ^ "\n")

let apply_changes style (plan : Plan.plan) =
  match Host.apply plan.changes with
  | Ok () ->
      List.iter (fun note -> line ("  " ^ dim style "next: " ^ note)) plan.notes;
      Changed
  | Error message ->
      report_failure style message;
      Failed

let report_change style change =
  line ("  " ^ symbol style change ^ " " ^ describe style change)

let report_plan context (plan : Plan.plan) =
  let style = context.style and request = context.request in
  line (title style plan.editor);
  report_problems style plan;
  if plan.problems <> [] then Refused
  else if request.print then (
    List.iter (print_snippet style) plan.snippets;
    Planned)
  else if plan.changes = [] then (
    line ("  " ^ green style "=" ^ " up to date");
    Unchanged)
  else (
    List.iter
      (fun change ->
        report_change style change;
        if request.dry_run then show_diff style change)
      plan.changes;
    if request.dry_run then Planned else apply_changes style plan)

let finish context outcomes =
  let count outcome = List.length (List.filter (( = ) outcome) outcomes) in
  let style = context.style in
  let parts =
    List.filter_map
      (fun (outcome, text) ->
        match count outcome with
        | 0 -> None
        | n -> Some (Printf.sprintf "%d %s" n text))
      [
        (Changed, "changed");
        ( Unchanged,
          if context.request.command = Uninstall then "not set up"
          else "up to date" );
        (Planned, if context.request.print then "printed" else "planned");
        (Refused, "refused");
        (Failed, "failed");
      ]
  in
  if parts <> [] then line ("\n" ^ bold style (String.concat ", " parts));
  if count Changed > 0 && context.request.command <> Uninstall then (
    line "Run `ag2o editor doctor` to check the server and editor versions.";
    line
      "Try the interactive proving examples: `ag2o editor examples DIR` copies \
       them into DIR.");
  if count Failed > 0 then 4 else if count Refused > 0 then 1 else 0

let header context verb =
  line
    (bold context.style ("ag2o editor " ^ verb)
    ^ dim context.style
        (" → "
        ^ shown context.style context.server
        ^ " (assets " ^ short_digest assets.digest ^ ")"
        ^
        if context.request.dry_run then ", dry run: nothing is written" else ""
        ));
  line ""

let setup context editors =
  header context "setup";
  List.map
    (fun editor ->
      Plan.setup context.paths ~server:context.server ~assets
        ~commands:(editor_commands context editor)
        ~force:context.request.force files editor
      |> report_plan context)
    editors
  |> finish context

let automatic_setup context =
  let found = List.filter (detected context.paths) Paths.editors in
  let ready, missing = List.partition (Plan.bundled assets) found in
  List.iter
    (fun editor ->
      line
        (dim context.style
           ("Skipping " ^ Paths.editor_title editor
          ^ ": this build does not bundle its extension.")))
    missing;
  if ready = [] then (
    line
      "No supported editor was found. Name one, for example `ag2o editor setup \
       neovim`.";
    0)
  else setup context ready

let update context =
  match List.filter (fun e -> installed context e <> None) Paths.editors with
  | [] ->
      line "No editor is set up yet; run `ag2o editor setup`.";
      0
  | editors -> setup context editors

let uninstall context editors =
  header context "uninstall";
  List.map
    (fun editor ->
      match installed context editor with
      | None ->
          line (title context.style editor);
          line ("  " ^ dim context.style "= not set up");
          Unchanged
      | Some _ ->
          report_plan context (Plan.uninstall context.paths files editor))
    editors
  |> finish context

(* {1 Status} *)

(* Why an installation with pending changes is outdated. *)
let outdated context (manifest : Manifest.t) changes =
  let other_assets = manifest.assets <> assets.digest in
  let other_server = manifest.server <> context.server in
  (if other_assets then [ "installed from other assets" ] else [])
  @ (if other_server then
       [ "editors run " ^ shown context.style manifest.server ]
     else [])
  @
  if other_assets || other_server then []
  else [ Printf.sprintf "%d files differ" (List.length changes) ]

let installed_state context editor (manifest : Manifest.t) =
  let style = context.style in
  match
    Plan.setup context.paths ~server:context.server ~assets
      ~commands:(editor_commands context editor)
      ~force:false files editor
  with
  | { problems = problem :: _; _ } -> red style ("needs attention: " ^ problem)
  | { changes = []; _ } ->
      green style "current" ^ dim style (" → " ^ shown style manifest.server)
  | { changes; _ } ->
      let reasons = outdated context manifest changes in
      yellow style ("outdated: " ^ String.concat ", " reasons)
      ^ dim style " (ag2o editor update)"

let state context editor =
  let style = context.style in
  if not (Plan.bundled assets editor) then dim style "not bundled in this build"
  else
    match Plan.installed context.paths files editor with
    | Error message -> red style ("unreadable manifest: " ^ message)
    | Ok (Some manifest) -> installed_state context editor manifest
    | Ok None when detected context.paths editor ->
        yellow style "found, not set up"
        ^ dim style (" (ag2o editor setup " ^ Paths.editor_name editor ^ ")")
    | Ok None -> dim style "not found"

let selected context =
  match context.request.editors with [] -> Paths.editors | editors -> editors

let status context =
  List.iter
    (fun editor ->
      line
        (Printf.sprintf "%-9s %s"
           (Paths.editor_title editor)
           (state context editor)))
    (selected context);
  0

(* {1 Doctor} *)

let member value key =
  match Json.member value key with
  | found -> found
  | exception Json.Duplicate_member _ -> None

let rec path value = function
  | [] -> Some value
  | key :: rest -> Option.bind (member value key) (fun value -> path value rest)

(* Initialize, shut down and exit, as an editor does. *)
let handshake server =
  let message fields =
    Json.object_ (("jsonrpc", Json.string "2.0") :: fields)
  in
  let empty = Json.object_ [] in
  let messages =
    [
      message
        [
          ("id", Json.int 1);
          ("method", Json.string "initialize");
          ( "params",
            Json.object_
              [
                ("processId", Json.null);
                ("rootUri", Json.null);
                ("capabilities", empty);
              ] );
        ];
      message [ ("method", Json.string "initialized"); ("params", empty) ];
      message [ ("id", Json.int 2); ("method", Json.string "shutdown") ];
      message [ ("method", Json.string "exit") ];
    ]
  in
  let* replies =
    Io.exchange_lsp (process server [ "lsp" ] ~timeout:30.) messages
  in
  match
    List.find_map
      (fun reply ->
        if member reply "id" = Some (Json.int 1) then
          Some (path reply [ "result"; "capabilities" ])
        else None)
      replies
  with
  | Some (Some capabilities) ->
      Ok
        (Option.bind
           (path capabilities [ "experimental"; "ag2o"; "version" ])
           Json.integer)
  | Some None -> Error "the initialize reply has no capabilities"
  | None -> Error "the server did not answer initialize"

(* The first [major.minor] in a version banner. *)
let version text =
  let digit i = i < String.length text && '0' <= text.[i] && text.[i] <= '9' in
  let rec number i value =
    if digit i then number (i + 1) ((10 * value) + Char.code text.[i] - 48)
    else (i, value)
  in
  let rec scan i =
    if i >= String.length text then None
    else if digit i && (i = 0 || not (digit (i - 1))) then
      let stop, major = number i 0 in
      if stop < String.length text && text.[stop] = '.' && digit (stop + 1) then
        Some (major, snd (number (stop + 1) 0))
      else scan stop
    else scan (i + 1)
  in
  scan 0

let minimum_version : Paths.editor -> ((int * int) * string) option = function
  | Neovim -> Some ((0, 10), "vim.fs.root and vim.lsp.start need Neovim 0.10")
  | Emacs -> Some ((29, 1), "Eglot is built into Emacs 29.1 and later")
  | Vscode | Helix | Zed -> None

type check =
  | Pass of string
  | Warn of string * string
  | Fail of string * string

let version_check editor (command, path) =
  match Io.run_process (process path [ "--version" ] ~timeout:20.) with
  | Error message -> Fail (command ^ ": " ^ message, "reinstall it")
  | Ok { output; _ } -> (
      let banner = List.hd (String.split_on_char '\n' (String.trim output)) in
      match (minimum_version editor, version output) with
      | Some (((major, minor) as minimum), reason), Some found
        when found < minimum ->
          Fail
            ( banner ^ ": " ^ reason,
              Printf.sprintf "upgrade to %d.%d or later" major minor )
      | _ -> Pass banner)

let manifest_checks context (manifest : Manifest.t) =
  let server =
    if entry manifest.server = Io.Executable_file then []
    else
      [
        Fail
          ( "the configured server " ^ manifest.server ^ " is missing",
            "ag2o editor update" );
      ]
  in
  let current =
    manifest.assets = assets.digest && manifest.server = context.server
  in
  server
  @ [
      (if current then Pass "setup is current"
       else
         Warn
           ( "installed by another ag2o build or for another executable",
             "ag2o editor update" ));
    ]

let editor_checks context editor =
  let version =
    match found_commands context.paths editor with
    | [] -> []
    | command :: _ -> [ version_check editor command ]
  in
  let installation =
    match Plan.installed context.paths files editor with
    | Error message ->
        [ Fail ("unreadable manifest: " ^ message, "ag2o editor uninstall") ]
    | Ok None ->
        [ Warn ("not set up", "ag2o editor setup " ^ Paths.editor_name editor) ]
    | Ok (Some manifest) -> manifest_checks context manifest
  in
  version @ installation

let show_check style = function
  | Pass text -> line ("  " ^ green style "ok " ^ text)
  | Warn (text, fix) ->
      line ("  " ^ yellow style "!  " ^ text);
      line ("     " ^ dim style ("fix: " ^ fix))
  | Fail (text, fix) ->
      line ("  " ^ red style "x  " ^ text);
      line ("     " ^ dim style ("fix: " ^ fix))

let server_check context =
  let server = shown context.style context.server in
  match handshake context.server with
  | Ok protocol ->
      let protocol =
        match protocol with
        | Some version -> Printf.sprintf " (ag2o protocol %d)" version
        | None -> ""
      in
      Pass (server ^ " lsp answers initialize" ^ protocol)
  | Error message ->
      Fail (server ^ " lsp: " ^ message, "reinstall ag2o or pass --server PATH")

let doctor context =
  let style = context.style in
  line (bold style "Server");
  let server = server_check context in
  show_check style server;
  let present editor =
    Plan.bundled assets editor
    && (detected context.paths editor || installed context editor <> None)
  in
  let editors =
    match context.request.editors with
    | [] -> List.filter present Paths.editors
    | editors -> editors
  in
  let checks =
    List.concat_map
      (fun editor ->
        line (title style editor);
        let checks = editor_checks context editor in
        List.iter (show_check style) checks;
        checks)
      editors
  in
  let failed = function Fail _ -> true | Pass _ | Warn _ -> false in
  if List.exists failed (server :: checks) then 1 else 0

(* {1 Examples} *)

(* Copying needs neither a home directory nor a server, so it runs before
   either is resolved. *)
let examples style request destination =
  line
    (bold style "ag2o editor examples"
    ^ dim style
        (" → " ^ shown style destination
        ^ if request.dry_run then ", dry run: nothing is written" else ""));
  line "";
  let plan =
    Copy.plan ~destination ~force:request.force files Example_assets.files
  in
  List.iter (report_failure style) plan.problems;
  if plan.problems <> [] then 1
  else (
    List.iter (report_change style) plan.changes;
    if plan.unchanged <> [] then
      line
        (Printf.sprintf "  %s %d up to date" (green style "=")
           (List.length plan.unchanged));
    if request.dry_run then 0
    else
      match Host.apply plan.changes with
      | Ok () ->
          line
            ("\nOpen " ^ shown style destination
           ^ " in an editor set up with `ag2o editor setup` and start with \
              holes_and_give.agda.");
          0
      | Error message ->
          report_failure style message;
          4)

(* {1 Entry} *)

let colored = function
  | Always -> true
  | Never -> false
  | Auto -> variable "NO_COLOR" = None && Io.stderr_is_terminal ()

let list_editors () =
  List.iter (fun editor -> line (Paths.editor_name editor)) Paths.editors;
  0

let refuse message =
  Io.write Io.Stderr ("ag2o editor: " ^ message ^ "\n");
  4

let run_command context =
  match (context.request.command, context.request.editors) with
  | Setup, [] -> automatic_setup context
  | Setup, editors -> setup context editors
  | Update, _ -> update context
  | Uninstall, editors -> uninstall context editors
  | Status, _ -> status context
  | Doctor, _ -> doctor context
  | (List | Examples), _ -> 0

let run arguments =
  let request = parse (Array.to_list arguments) in
  match request with
  | { command = Examples; directory = Some destination; _ } ->
      let style = { color = colored request.color; home = "" } in
      examples style request destination
  | { command = List; _ } -> list_editors ()
  | { prefix; server; color; _ } -> (
      let platform = Paths.platform_of_system Assets.system in
      match Paths.resolve ~platform ~prefix variable with
      | Error Missing_home ->
          refuse "HOME is not set; pass --prefix DIR to choose a home"
      | Ok paths -> (
          match server_path paths ~server with
          | Error message -> refuse message
          | Ok server ->
              let home = if prefix = None then paths.home else "" in
              let style = { color = colored color; home } in
              run_command { request; paths; server; style }))
