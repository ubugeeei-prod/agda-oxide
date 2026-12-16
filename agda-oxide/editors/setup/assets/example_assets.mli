(** The interactive proving examples bundled into this build of ag2o, which
    [ag2o editor examples DIR] copies into a workspace. *)

val system : string
(** OCaml's [system] configuration value of the build. *)

val digest : string
(** A digest of every example path and its bytes. *)

val files : (string * string) list
(** Each example module by its path below [agda-oxide/editors], such as
    [examples/holes_and_give.agda], and the suite's [examples/examples.json], in
    path order. *)
