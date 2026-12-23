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
  relation : relation;
}

(** What a hover shows beside a declaration. *)
and relation =
  | Unrelated
  | Constructors of member list
      (** A datatype's constructors, in order, at most 16. *)
  | Fields of member list  (** A record's fields, in order, at most 16. *)
  | Constructor_of of string  (** The datatype a constructor builds. *)
  | Field_of of string  (** The record a field projects. *)

and member = { member_name : string; member_type : string option }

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
(** Markdown for an editor hover: an [agda] code block with the signature as the
    checker prints it (one argument per line past 72 characters, [data] or
    [record] before a type), a caption with the kind in bold (and the datatype
    or record of a constructor or field), the qualified name, the defining
    module and its [BUILTIN] bindings, a datatype's constructors or a record's
    fields with their types (8 at most), and, after a rule, the comment written
    right before its declaration. *)

val caption_kind : kind -> string
(** The kind as a hover names it: [data type], [record], [constructor], [field],
    [function], [bound variable], … *)

val signature : string -> string -> string
(** [signature name type_]: [name : type_] on one line, or the type below the
    name split at its top-level arrows when the line is longer than 72
    characters. *)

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

val same_site : site -> site -> bool
(** Whether two sites are the same span of the same module's file. *)

val selected : t -> Source.t -> offset:int -> occurrence option
(** [at_cursor], else the pattern binder of [source] whose site the cursor is
    on: such a binder can have uses but no occurrence of its own. *)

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
