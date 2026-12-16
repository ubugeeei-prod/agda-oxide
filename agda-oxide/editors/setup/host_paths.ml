type editor = Vscode | Neovim | Emacs | Helix | Zed

let editors = [ Vscode; Neovim; Emacs; Helix; Zed ]

let editor_name = function
  | Vscode -> "vscode"
  | Neovim -> "neovim"
  | Emacs -> "emacs"
  | Helix -> "helix"
  | Zed -> "zed"

let editor_of_name = function
  | "vscode" | "code" -> Some Vscode
  | "neovim" | "nvim" -> Some Neovim
  | "emacs" -> Some Emacs
  | "helix" | "hx" -> Some Helix
  | "zed" -> Some Zed
  | _ -> None

let editor_title = function
  | Vscode -> "VS Code"
  | Neovim -> "Neovim"
  | Emacs -> "Emacs"
  | Helix -> "Helix"
  | Zed -> "Zed"

let commands = function
  | Vscode -> [ "code"; "code-insiders"; "codium"; "cursor" ]
  | Neovim -> [ "nvim" ]
  | Emacs -> [ "emacs" ]
  | Helix -> [ "hx"; "helix" ]
  | Zed -> [ "zed"; "zeditor" ]

type platform = Macos | Linux | Windows

let platform_of_system = function
  | "macosx" -> Macos
  | "mingw" | "mingw64" | "win32" | "win64" | "cygwin" -> Windows
  | _ -> Linux

type t = {
  platform : platform;
  home : string;
  config_home : string;
  data_home : string;
  application_data : string;
}

type error = Missing_home

let separator = function Windows -> "\\" | Macos | Linux -> "/"

(* A component never starts with a separator, so a root such as [/] keeps
   exactly one. *)
let join_on platform = function
  | [] -> ""
  | first :: rest ->
      let separator = separator platform in
      List.fold_left
        (fun path component ->
          if component = "" then path
          else if String.ends_with ~suffix:separator path || path = "" then
            path ^ component
          else path ^ separator ^ component)
        first rest

let join paths = join_on paths.platform

let absolute platform path =
  match platform with
  | Windows ->
      String.length path >= 3
      && path.[1] = ':'
      && (path.[2] = '\\' || path.[2] = '/')
      || String.starts_with ~prefix:"\\\\" path
  | Macos | Linux -> String.starts_with ~prefix:"/" path

let resolve ~platform ~prefix (variable : string -> string option) =
  let variable name =
    match prefix with
    | Some _ -> None
    | None -> (
        match variable name with
        | Some value when absolute platform value -> Some value
        | Some _ | None -> None)
  in
  let home =
    match prefix with
    | Some _ as home -> home
    | None -> (
        match platform with
        | Windows -> variable "USERPROFILE"
        | Macos | Linux -> variable "HOME")
  in
  match home with
  | None -> Error Missing_home
  | Some home ->
      let under components = join_on platform (home :: components) in
      let either name default = Option.value (variable name) ~default in
      let paths =
        match platform with
        | Windows ->
            let roaming = either "APPDATA" (under [ "AppData"; "Roaming" ]) in
            {
              platform;
              home;
              config_home = roaming;
              data_home = either "LOCALAPPDATA" (under [ "AppData"; "Local" ]);
              application_data = roaming;
            }
        | Macos | Linux ->
            let config_home = either "XDG_CONFIG_HOME" (under [ ".config" ]) in
            {
              platform;
              home;
              config_home;
              data_home = either "XDG_DATA_HOME" (under [ ".local"; "share" ]);
              application_data =
                (if platform = Macos then
                   under [ "Library"; "Application Support" ]
                 else config_home);
            }
      in
      Ok paths

let ag2o_data paths =
  match paths.platform with
  | Macos -> join paths [ paths.application_data; "ag2o" ]
  | Linux | Windows -> join paths [ paths.data_home; "ag2o" ]

let manifest paths editor =
  join paths [ ag2o_data paths; "editors"; editor_name editor ^ ".manifest" ]

type vscode_variant = {
  title : string;
  command : string;
  settings : string;
  extensions : string;
}

let vscode_variants paths =
  List.map
    (fun (title, command, user, extensions) ->
      {
        title;
        command;
        settings =
          join paths [ paths.application_data; user; "User"; "settings.json" ];
        extensions = join paths [ paths.home; extensions; "extensions" ];
      })
    [
      ("VS Code", "code", "Code", ".vscode");
      ( "VS Code Insiders",
        "code-insiders",
        "Code - Insiders",
        ".vscode-insiders" );
      ("VSCodium", "codium", "VSCodium", ".vscode-oss");
      ("Cursor", "cursor", "Cursor", ".cursor");
    ]

let neovim_config paths =
  match paths.platform with
  | Windows -> join paths [ paths.data_home; "nvim" ]
  | Macos | Linux -> join paths [ paths.config_home; "nvim" ]

let neovim_data paths =
  match paths.platform with
  | Windows -> join paths [ paths.data_home; "nvim-data" ]
  | Macos | Linux -> join paths [ paths.data_home; "nvim" ]

let neovim_package paths =
  join paths [ neovim_data paths; "site"; "pack"; "ag2o"; "start"; "ag2o" ]

let emacs_directories paths =
  [
    join paths [ paths.home; ".emacs.d" ];
    join paths [ paths.config_home; "emacs" ];
  ]

let emacs_init_files paths =
  [
    join paths [ paths.home; ".emacs.el" ]; join paths [ paths.home; ".emacs" ];
  ]
  @ List.map
      (fun directory -> join paths [ directory; "init.el" ])
      (emacs_directories paths)

let helix_config paths = join paths [ paths.config_home; "helix" ]

let zed_config paths =
  match paths.platform with
  | Windows -> join paths [ paths.config_home; "Zed" ]
  | Macos | Linux -> join paths [ paths.config_home; "zed" ]
