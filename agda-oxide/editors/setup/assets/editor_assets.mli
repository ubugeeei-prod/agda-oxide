(** The editor files bundled into this build of ag2o. *)

val system : string
(** OCaml's [system] configuration value of the build, such as [macosx]. *)

val digest : string
(** A digest of every asset path and its bytes, which identifies the assets that
    an installation came from. *)

val files : (string * string) list
(** Each asset by its path below [agda-oxide/editors], such as
    [neovim/plugin/agda.lua], in path order. *)
