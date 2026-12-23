@@ portable

type constructor_mode = Not_inline | Inline_eta | Inline_non_eta
type literal = From_nat | From_neg | From_string

module Ids : Hashtbl.S with type key = int
(** Tables keyed by global, metavariable, and interface identities. They hash
    and compare keys as integers. *)

(** [Ordinary names] keeps up to 32 simple spellings whose absence rules out a
    written use. [Undecided] includes aliases and operators. *)
type usage = private No_usage | Ordinary of string list | Undecided

(** What a checked module gives to the modules that import it.

    Checking a module binds builtins and registers instances for the whole
    session, and every module checked later sees them. A [view] holds such
    bindings. The session has one for everything that the modules loaded so far
    have bound, and each module being checked has one for what its own imports
    bring. A module that saw nothing outside its own view is a function of its
    bytes and of the modules it imports, and its interface can stand for
    checking it again. *)

type 'scope t = private {
  id : int;  (** Identifies the check that made it, among those of a worker. *)
  path : string;
  source : Source.t;
  scope : 'scope;  (** The names it exports. *)
  events : 'scope event list;  (** What its check did, in order. *)
  replay : 'scope event list;
      (** The part of [events] that changes the view of an importer, in order.
          Imports that bring nothing are left out, as are those that an earlier
          one brings along. *)
  options : Options.t;
      (** The options it was checked with, which its importers must be
          compatible with. *)
  warnings : Warnings.report list;
      (** The warnings its check reported, in order, with positions in [source]. *)
  import_warning : string option;  (** Message the importer must report. *)
  usage_warnings : (int * string) list;
      (** Messages attached to definitions and pattern synonyms, keyed by
          identity. *)
  usage : usage;  (** Usage warnings in this module and its imports. *)
  cost : int;  (** Steps of its own check, without those of its imports. *)
  reusable : bool;
      (** It saw nothing that its imports did not bring, and so did they. *)
}

and 'scope event =
  | Imported of string * 'scope t
      (** The name it imported and the module that answered. *)
  | Bound of string * int  (** A builtin and the definition it names. *)
  | Literal_converter of literal * int
  | Naturals of { zero : int; suc : int }
      (** The constructors that natural literals stand for. *)
  | Boolean of { value : bool; constructor : int }
  | Instance of { head : int; candidate : int }
  | Inference_mark of int
  | Constructor_mode of int * constructor_mode
  | Rewrite_relation of int
      (** A relation bound by [BUILTIN REWRITE]. Agda keeps a set of them. *)
  | Rewrite_rule of int  (** The number of a checked rewrite rule. *)

type 'scope view

val view : unit -> 'scope view
(** Nothing bound and nothing imported. *)

val fork : 'scope view -> 'scope view
(** Copy the writable indexes while sharing the immutable events and values. *)

val imported_globals : 'scope view -> first:int -> limit:int -> unit
(** The global ids allocated by a nested module check, excluding [limit]. *)

val local_ordinal : Term.t -> 'scope view -> int -> int
(** Position of an owned global among the definitions of its source module. *)

val inference_marks : 'scope view -> Term.Inference_ids.t

val mark_for_inference :
  Term.t -> loaded:'scope view -> 'scope view -> int -> unit
(** A mark on an imported function is local. Only a mark in the function's
    defining file travels with its interface. *)

val mark_constructor :
  Term.t -> loaded:'scope view -> 'scope view -> int -> constructor_mode -> unit
(** Only the defining file exports an INLINE or NOINLINE constructor mark. An
    annotation on an imported constructor affects the current file. *)

val has_inline_non_eta : 'scope view -> bool

val constructor_mode : 'scope view -> int -> constructor_mode
(** Eta wrappers can expose nested marked constructors. *)

val happened : loaded:'scope view -> 'scope view -> 'scope event -> unit
(** The module being checked did something. Both views receive it, and it is
    kept for the module's interface. For an import, everything that the imported
    module and its imports did is brought into each view that does not have it
    yet, in the order it happened. *)

val builtin : loaded:'scope view -> 'scope view -> string -> int option
(** What the session binds a builtin to. When the module's own view answers
    otherwise, the module is no longer reusable. *)

val bound : 'scope view -> string -> int option
(** What the module's own view binds a builtin to: a binding made by the module
    or brought by its imports. Agda binds each builtin at most once in that
    scope. *)

val conflict : 'scope view -> 'scope t -> string option
(** A builtin or literal converter that importing the interface would bind to
    something other than what the view already binds it to. Agda rejects such an
    import as a duplicate binding. *)

val literal_converter : 'scope view -> literal -> int
[@@zero_alloc strict]
(** The converter definition the current module can use, or [-1] when no local
    declaration or import bound it. *)

val candidates : 'scope view -> int -> int list
(** The instances registered for a head, newest first. *)

val naturals : 'scope view -> (int * int) option
(** The constructors that natural literals stand for, zero first. *)

val boolean : 'scope view -> bool -> int option

val rewrite_relations : 'scope view -> int list
(** The relations that rewrite rules may target. *)

val rewrite_rules : 'scope view -> int list
[@@zero_alloc strict]
(** The immutable rule numbers in scope, newest first. The list is shared across
    events that add no rules. *)

val spend : 'scope view -> int -> unit
(** Steps that the check of an import took, which are not the module's own. *)

val warn_on_import : 'scope view -> string -> unit
(** Set the module's warning on import, replacing any earlier message. *)

val note_usage_warning : 'scope view -> string option -> unit
(** Record a plain spelling or [None] if absence is inconclusive. *)

val has_local_spellings : 'scope view -> bool
(** Whether the current file has ordinary names to check for aliases. *)

val warn_on_usage : 'scope view -> int -> string -> unit
(** Attach a local warning to the given identity. *)

val usage_warning : 'scope view -> int -> string option
(** The warning for this identity. Imported warnings take precedence. *)

val finish :
  loaded:'scope view ->
  'scope view ->
  id:int ->
  path:string ->
  source:Source.t ->
  scope:'scope ->
  options:Options.t ->
  warnings:Warnings.report list ->
  steps:int ->
  'scope t
(** The interface of a module whose check took [steps] in all. The session
    already has what the module did, so importing it later brings nothing to
    [loaded] twice. *)
