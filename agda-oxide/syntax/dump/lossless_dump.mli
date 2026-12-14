@@ portable

(** The human-readable lossless dump of tokens and concrete syntax. *)

val render : ?max_bytes:int -> ?max_depth:int -> Parse.t -> string
(** Render a human-readable view of the lossless token tree and concrete syntax
    for inspection. The current format starts with [agx-ir lossless v1] and uses
    half-open byte offsets. The default output budget is 1 MiB and the default
    nesting limit is 256. Exceeding a limit raises [Resource_exhausted]. *)

val render_tokens : ?max_bytes:int -> ?max_depth:int -> Lex.t -> string
(** Dump the lossless token tree, including lexical errors, when concrete
    parsing did not produce a result. The same limits apply. *)

(** {1 Failures}

    Negative limits raise [Invalid_argument]. *)

type resource =
  | Output_bytes  (** The rendering would exceed [max_bytes]. *)
  | Nesting  (** A row would be nested deeper than [max_depth]. *)

exception Resource_exhausted of resource
