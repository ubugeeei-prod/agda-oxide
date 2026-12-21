@@ portable

(** Parse and check file and declaration pragmas. *)

val pragma_body : Session.state -> int -> string
val pragma_words : string -> string list

val possible_usage_warning : Session.state -> Interface.usage -> bool
(** Conservative test of whether an imported warning could fire here. *)

val finish_usage_warnings : Session.state -> unit
(** Check for local aliases before publishing an interface. *)

include module type of Builtin_signatures
include module type of Intrinsic_bindings
include module type of Builtin_datatypes

(* Keep constructor fields and roles owned by the public Pragmas module. *)
type reflection_field =
  | Builtin of string
  | Container of string * reflection_field
  | Pair of reflection_field * reflection_field

type reflection_shape =
  | Wrapper of string * string
  | Closed of (string * reflection_field list) list

val reflection_data : (string * reflection_shape) list
val reflection_roles : (string * (string * reflection_field list option)) list
val reflection_operations : string list

val reflection_container :
  Session.state -> int -> string -> int -> Term.datatype -> string -> unit

val reflection_field :
  Session.state -> int -> string -> reflection_field -> Term.term

val reflection_operation : Session.state -> int -> string -> Term.term

include module type of Builtin_bindings

(** Apply file flags in source order and handle declaration pragmas. *)

val refuse_unsupported : Session.state -> int -> unit
val file_options : Session.state -> library:Session.library -> Parse.t -> unit
val unsafe_pragma : string -> string option
val pragma_token : Lex.t -> int -> int
val warning_message : Session.state -> int -> string -> Lex.t -> int -> string
val import_warning : Session.state -> int -> string -> unit

val pragma_name :
  Session.state -> int -> string -> Lex.t -> string list * string * int

val usage_warning : Session.state -> Context.t -> int -> string -> unit

val injective_for_inference :
  Session.state -> Context.t -> int -> string -> unit

val not_projection_like : Session.state -> Context.t -> int -> String.t -> unit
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
val pragma : Session.state -> Context.t -> int -> unit
