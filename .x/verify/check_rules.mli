(** The Dune rules that [verify check-rules] generates for the [@@self] and
    [@lint] aliases, as text. Paths are relative to the workspace root; the
    rules depend on them from the generated file's directory. *)

val self : prelude:string option -> string list -> string
(** One rule that checks the specifications with ag2o in every evaluation mode,
    in sequence, with the prelude directory as an include when the workspace has
    one. Each required proof also selects its sibling [.agda] files. *)

val libraries :
  modules:(Agda_library.t -> string list) ->
  (Agda_library.t * Agda_library.t list) list ->
  string
(** One rule per library with modules that checks them with ag2o in every
    evaluation mode. ag2o applies the owning library file, which the rule
    depends on, but does not resolve [depend:], so each dependency's directory
    is an explicit include and its files are dependencies. A foreign library is
    checked without [--safe]; its own flags omit it. *)

val lint : action:string -> string list -> string
(** One [@lint] rule per directory that runs [action] on its sources. An Agda
    source includes its sibling [.agda] files in the same rule. *)

val test_modules : string list -> string
(** The [@lint] rule that runs [verify test-modules] on the Dune files and the
    sources of the test modules that they list. No rule without sources. *)
