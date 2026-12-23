@@ portable

(** Parse and check file and declaration pragmas. *)

val pragma_body : Session.state -> int -> string
val pragma_words : string -> string list

val possible_usage_warning : Session.state -> Interface.usage -> bool
(** Conservative test of whether an imported warning could fire here. *)

val finish_usage_warnings : Session.state -> unit
(** Check for local aliases before publishing an interface. *)

val reflection_operations : string list
(** The builtin names of the reflection monad's postulated operations. *)

(** {1 Primitive declarations} *)

val primitive : Session.state -> int -> string -> Term.value -> Term.definition
(** Check the declared type of a primitive and return the kernel operation that
    it installs. *)

val kan_type : Session.state -> int -> string -> Term.term option
(** The complete type of a Kan operation, whose declaration leaves the type of
    an unused interval binder open. *)

val complete_composition :
  Session.state -> Term.kan_names -> composition:int -> unit
(** Let [primComp] reduce once homogeneous composition is declared. *)

val bind_kan : Session.state -> int -> string -> int -> unit
(** Record a Glue primitive under its name. *)

(** {1 Pragmas} *)

val file_options : Session.state -> library:Session.library -> Parse.t -> unit
(** Apply the library's flags and then the file's leading OPTIONS pragmas. *)

val pragma : Session.state -> Context.t -> int -> unit
(** Check the declaration pragma at a token. *)

val is_catchall : Session.state -> int -> bool

val non_terminating_signature : Session.state -> int -> string list -> bool
(** Recognize both spellings in an ordinary signature position and report the
    obsolete pragma. *)

val seal_non_terminating : Session.state -> int -> int list -> unit
(** Seal the pending signatures after matching their name tokens in reverse
    declaration order. *)

val terminating_allowed : Session.state -> bool
(** Whether a TERMINATING pragma may assume termination: not under --safe, where
    the pragma diagnostic reports it. *)

val invalid_catchall : Session.state -> int -> unit
