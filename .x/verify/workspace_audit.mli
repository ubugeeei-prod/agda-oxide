(** Audits of the workspace inventory. Each raises [Logged_command.Failed] at
    the first violation. *)

val check_naming : unit -> unit
(** Every authored file below the implementation roots, the site's [apps], and
    the owned fixtures has an aligned name: see {!filename_problem}. Installed
    packages and build and test output are skipped. *)

val filename_problem : string -> string option
(** The violation of one path, if any. A snapshot must be in a [.snap]
    directory. Other names use lowercase letters, digits, [_], and [.], except
    standard names ([README.md], [dune], [dune-project]), Agda interfaces,
    library files whose base name is aligned, Cargo's manifest and lock file in
    [lib/cranelift], and pnpm's lock and workspace files in [apps]. Pinned
    fixture trees and the owner's design handoff in [web/brand/public/design]
    are exempt. *)

val check_dependencies : unit -> unit
(** Every Dune library, including those of the site's [apps], declares only the
    dependencies that [Dependency_policy] admits, and Dune's report of the
    external library dependencies agrees. *)

val check_licenses : unit -> int
(** Every locked crate of the Cranelift bridge has a reviewed license and
    notice. Returns the number of locked packages. *)

val check_lines : strict:bool -> unit
(** Check the physical length of authored sources. Strict mode reports every
    file over 666 lines. The combined check also reads the remaining ceilings. *)

val line_violations :
  read:(string -> string) -> limits:string list -> string list -> string list
(** Rank violations by decreasing line count, then path. Each limit is a
    tab-separated path and count. *)

val physical_lines : string -> int
(** Count lines including the last one when it has no newline. *)
