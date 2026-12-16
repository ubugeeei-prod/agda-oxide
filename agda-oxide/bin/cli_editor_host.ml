(* The host as [ag2o editor] sees it: environment, files, the search path
   and editor processes, all through Cli_io. *)

module Io = Cli_io
module Paths = Editor_setup.Host_paths
module Plan = Editor_setup.Setup_plan

let ( let* ) = Result.bind

let variable name =
  match Io.read (Io.Environment name) ~limit:0 with
  | Ok value -> value
  | Error _ -> None

let entry path =
  match Io.read (Io.Entry path) ~limit:0 with
  | Ok entry -> entry
  | Error _ -> Io.Missing

let canonical path =
  match Io.read (Io.Canonical_directory path) ~limit:0 with
  | Ok canonical -> canonical
  | Error _ -> None

let configuration_limit = 16 * 1024 * 1024

let files : Plan.files =
  {
    read =
      (fun path ->
        match Io.read (Io.Import path) ~limit:configuration_limit with
        | Ok source -> Ok (Option.map Source.bytes source)
        | Error Io.Input_limit -> Error "the file is larger than 16 MiB"
        | Error (Io.Io_error message) -> Error message);
    exists = (fun path -> entry path <> Io.Missing);
  }

(* The executable that [name] runs from the search path. *)
let search_path (paths : Paths.t) name =
  let windows = paths.platform = Paths.Windows in
  let names =
    if windows then List.map (( ^ ) name) [ ".exe"; ".cmd"; ".bat" ]
    else [ name ]
  in
  match variable "PATH" with
  | None -> None
  | Some search ->
      String.split_on_char (if windows then ';' else ':') search
      |> List.find_map (fun directory ->
             if directory = "" then None
             else
               List.find_map
                 (fun name ->
                   let path = Paths.join paths [ directory; name ] in
                   match entry path with
                   | Io.Executable_file -> Some path
                   | Io.Regular_file when windows -> Some path
                   | _ -> None)
                 names)

let found_commands paths editor =
  List.filter_map
    (fun command ->
      Option.map (fun path -> (command, path)) (search_path paths command))
    (Paths.commands editor)

let configuration_markers paths : Paths.editor -> string list = function
  | Vscode ->
      List.concat_map
        (fun (variant : Paths.vscode_variant) ->
          [ Filename.dirname variant.settings; variant.extensions ])
        (Paths.vscode_variants paths)
  | Neovim -> [ Paths.neovim_config paths ]
  | Emacs -> Paths.emacs_init_files paths @ Paths.emacs_directories paths
  | Helix -> [ Paths.helix_config paths ]
  | Zed -> [ Paths.zed_config paths ]

let detected paths editor =
  found_commands paths editor <> []
  || List.exists files.exists (configuration_markers paths editor)

(* A package manager's stable link on the search path survives upgrades that
   move the executable it names. *)
let server_path paths ~server =
  match server with
  | Some path -> Ok path
  | None -> (
      match Io.read Io.Executable ~limit:0 with
      | Error (Io.Io_error message) -> Error message
      | Error Io.Input_limit -> Error "cannot resolve the running executable"
      | Ok executable -> (
          match search_path paths "ag2o" with
          | Some linked when canonical linked = Some executable -> Ok linked
          | Some _ | None -> Ok executable))

let process program arguments ~timeout : Io.process =
  { program; arguments; input = ""; timeout; output_limit = 1024 * 1024 }

let status_text : Io.process_status -> string = function
  | Exited code -> Printf.sprintf "exited with status %d" code
  | Signaled signal -> Printf.sprintf "stopped by signal %d" signal
  | Timed_out -> "timed out"

let apply_change : Plan.change -> (unit, string) result = function
  | Write { path; before; after; backup } ->
      let* () = Io.make_directories (Filename.dirname path) in
      let* () =
        match before with
        | Some before when backup ->
            Io.write_files [ (Plan.backup_path path, before) ]
        | Some _ | None -> Ok ()
      in
      Io.write_files [ (path, after) ]
  | Delete { path; _ } | Prune path -> Io.remove_entry path
  | Run { command; arguments } -> (
      match Io.run_process (process command arguments ~timeout:600.) with
      | Ok { status = Exited 0; _ } -> Ok ()
      | Ok { status; output } ->
          Error
            (String.concat " " (command :: arguments)
            ^ " " ^ status_text status ^ "\n" ^ String.trim output)
      | Error message -> Error (command ^ ": " ^ message))

let apply changes =
  List.fold_left
    (fun result change -> Result.bind result (fun () -> apply_change change))
    (Ok ()) changes
