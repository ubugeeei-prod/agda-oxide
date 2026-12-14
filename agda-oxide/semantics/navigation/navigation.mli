@@ portable

(** What the names of one checked source refer to, for hover and go to
    definition.

    Checking records each resolved name occurrence by its UTF-8 byte span in the
    checked source. Its symbol says what the name stands for, how the checker
    prints its type, and where it is declared. The index holds plain values
    only: it shares nothing with the checker's state. *)

type occurrence = { start : int; length : int; symbol : symbol }

and symbol = {
  name : string;  (** As it is written where it is declared. *)
  qualified : string;  (** With the module that declares it. *)
  kind : kind;
  type_ : string option;
      (** The type, printed in the context of the occurrence for a variable.
          Absent when it could not be printed within the index's budget. *)
  module_name : string option;  (** The module that declares it. *)
  builtins : string list;  (** The [BUILTIN] names bound to it, in order. *)
  site : site option;  (** Its declaration, when a source declares it. *)
}

and kind =
  | Function
  | Postulate
  | Primitive
  | Datatype
  | Record
  | Constructor
  | Field
  | Macro
  | Pattern_synonym
  | Generalizable
  | Variable
  | Module
  | Sort
  | Literal

and site = {
  site_module : string;
  path : string;
      (** The checked file's path, or [<builtin>/] and the module name for an
          embedded builtin module. *)
  source : Source.t;  (** The snapshot the byte span addresses. *)
  site_start : int;
  site_length : int;
}

type highlight = {
  offset : int;  (** Start byte of the occurrence. *)
  width : int;  (** Its length in bytes. *)
  role : kind;
  library : bool;  (** Declared by an embedded builtin module or the kernel. *)
  declaration : bool;  (** The name's own declaration in the checked source. *)
}
(** What a highlighter needs of an occurrence, without its type or site. *)

type t : immutable_data

val find : t -> offset:int -> occurrence option
(** The innermost occurrence whose span contains the byte at [offset]. *)

val at_cursor : t -> offset:int -> occurrence option
(** [find] at [offset], else at the byte before it: an editor cursor placed
    right after a name still names it. *)

val hover : occurrence -> string
(** Markdown for an editor hover: the name and its type as the checker prints
    them, the kind, the qualified name, the defining module, its [BUILTIN]
    bindings, and the comment written right before its declaration. *)

val kind_name : kind -> string

(** {1 Building} *)

val empty : t

val build : source_length:int -> truncated:bool -> occurrence list -> t
(** Index occurrences listed in recording order. A span outside
    [[0, source_length]] or of length zero is dropped. A later occurrence of an
    exact span replaces an earlier one, and one that partly overlaps a kept span
    is dropped, so the kept spans nest. [truncated] records that the recorder
    dropped occurrences at its budget. *)

val occurrences : t -> occurrence list
(** In source order, outer spans first. *)

val truncated : t -> bool

(** {1 Declarations} *)

val documentation : site -> string option
(** The comment written immediately before the line of a declaration: line
    comments on consecutive lines, or one block comment that ends that line,
    without their delimiters. A pragma is no documentation. At most 4 KiB of
    comment text is read. *)

(** {1 Builtin modules}

    The embedded builtin modules have no file. They are exposed to editors as
    read-only documents under the [agx-builtin] URI scheme:
    [agx-builtin:/Agda.Builtin.Nat.agda] names [Agda.Builtin.Nat]. *)

val builtin_scheme : string

val builtin_module : path:string -> string option
(** The module of a [<builtin>/] path. *)

val builtin_uri : string -> string
(** The URI of an embedded module. *)

val builtin_uri_module : string -> string option
(** The module a builtin URI names. *)
