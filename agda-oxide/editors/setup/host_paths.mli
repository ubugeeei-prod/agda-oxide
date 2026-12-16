(** Where each editor keeps its configuration and where [ag2o editor setup]
    keeps the files it owns, on macOS, Linux and Windows. The caller supplies
    the environment; nothing here reads the process state. *)

(** {1 Editors} *)

type editor = Vscode | Neovim | Emacs | Helix | Zed

val editors : editor list
(** Every supported editor, in the order commands report them. *)

val editor_name : editor -> string
(** The command-line name: [vscode], [neovim], [emacs], [helix] or [zed]. *)

val editor_of_name : string -> editor option
(** Accept the command-line name and the aliases [code], [nvim] and [hx]. *)

val editor_title : editor -> string
(** The editor's own name, for messages. *)

val commands : editor -> string list
(** The executables that indicate an installed editor, most common first. *)

(** {1 The host} *)

type platform = Macos | Linux | Windows

val platform_of_system : string -> platform
(** Interpret OCaml's [system] configuration value, such as [macosx], [linux] or
    [mingw64]. Other Unix systems use the Linux layout. *)

type t = private {
  platform : platform;
  home : string;
  config_home : string;
      (** [XDG_CONFIG_HOME] or [~/.config]; [%APPDATA%] on Windows. *)
  data_home : string;
      (** [XDG_DATA_HOME] or [~/.local/share]; [%LOCALAPPDATA%] on Windows. *)
  application_data : string;
      (** [~/Library/Application Support] on macOS, [config_home] on Linux and
          [%APPDATA%] on Windows. *)
}

type error =
  | Missing_home
      (** Neither a prefix nor [HOME] ([USERPROFILE] on Windows) names a home. *)

val resolve :
  platform:platform ->
  prefix:string option ->
  (string -> string option) @ local ->
  (t, error) result
(** Read the variables through the callback. A [prefix] replaces the home
    directory and ignores every variable, so a staged or test installation never
    reaches the real configuration. Relative XDG values are ignored, as the XDG
    specification requires. *)

val join : t -> string list -> string
(** Join path components with the platform's separator. *)

(** {1 Locations} *)

val ag2o_data : t -> string
(** The directory of the files that [ag2o editor setup] owns: installed assets,
    generated packages and manifests. *)

val manifest : t -> editor -> string
(** The record of what setup installed for an editor. *)

type vscode_variant = {
  title : string;
  command : string;  (** The command-line launcher, such as [code]. *)
  settings : string;  (** The user [settings.json]. *)
  extensions : string;  (** The directory of installed extensions. *)
}

val vscode_variants : t -> vscode_variant list
(** VS Code, VS Code Insiders, VSCodium and Cursor. *)

val neovim_config : t -> string
(** [nvim] under the configuration home; [%LOCALAPPDATA%\nvim] on Windows. *)

val neovim_package : t -> string
(** The start package that Neovim loads without configuration. *)

val emacs_directories : t -> string list
(** The candidate user directories, in Emacs's order of preference: [~/.emacs.d]
    and then [emacs] under the configuration home. *)

val emacs_init_files : t -> string list
(** The candidate init files, in the order Emacs reads the first that exists. *)

val helix_config : t -> string
val zed_config : t -> string
