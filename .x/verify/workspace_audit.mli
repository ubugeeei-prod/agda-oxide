(** Audits of the workspace inventory. Each raises [Logged_command.Failed] at
    the first violation. *)

val check_naming : unit -> unit
(** Every authored file below the implementation roots and the owned fixtures
    has an aligned name: see {!filename_problem}. *)

val filename_problem : string -> string option
(** The violation of one path, if any. A snapshot must be in a [.snap]
    directory. Other names use lowercase letters, digits, [_], and [.], except
    standard names ([README.md], [dune], [dune-project]), Agda interfaces,
    library files whose base name is aligned, and Cargo's manifest and lock file
    in [lib/cranelift]. Pinned fixture trees are exempt. *)

val check_dependencies : unit -> unit
(** Every Dune library declares only the dependencies that [Dependency_policy]
    admits, and Dune's report of the external library dependencies agrees. *)

val check_licenses : unit -> int
(** Every locked crate of the Cranelift bridge has a reviewed license and
    notice. Returns the number of locked packages. *)
