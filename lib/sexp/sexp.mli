(** S-expressions as Dune writes them: atoms, quoted atoms, and parenthesized
    groups, with [;] comments to the end of a line. *)

type t = Atom of string | Group of t list

exception Error of { position : int; message : string }
(** The input is not one well-formed value. [position] is a byte offset. *)

exception Resource_exhausted
(** The input nests deeper or holds more values than allowed. Distinct from
    [Error]: the input may be well-formed. *)

val parse : ?max_depth:int -> ?max_values:int -> string -> t
(** Read exactly one value. Whitespace and comments may surround it; anything
    else after it is an error. Nesting is tracked on an explicit stack, so the
    depth of the input never becomes the depth of the call stack. [max_depth]
    defaults to 256 and [max_values] to one million. Both limits must be
    nonnegative. A negative limit raises [Invalid_argument] before parsing. *)

val parse_many : ?max_depth:int -> ?max_values:int -> string -> t list
(** Read every value of a file, in order. Limits have the same defaults as
    [parse]. Negative limits raise [Invalid_argument] even for an empty file. *)
