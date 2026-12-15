(** The declaration outline, import links, line folds and syntax selections of a
    document. *)

val symbols : Workspace.document -> Json.t
(** One symbol per declared name, in source order: functions and postulates,
    datatypes and their constructors, records with their constructors and
    fields, and modules with their contents. At most 1024 symbols and 1 MiB of
    names; past either, the request fails with [-32001]. A document that does
    not parse has no symbols. *)

val document_links :
  Workspace.document ->
  target:(start:int -> length:int -> string option) @ local ->
  Json.t
(** Link only the imported module names for which [target] returns a URI. Visit
    up to 262,144 declarations, with at most 1,024 import lookups and 1 MiB of
    target URIs per request. *)

val max_folding_ranges : int

val folding_ranges : limit:int -> Workspace.document -> Json.t
(** Multiline declaration blocks from the current syntax, outermost first at
    each start line, with at most [limit] ranges. Parse errors yield an empty
    array. *)

val selection_ranges : Workspace.document -> Json.t -> Json.t
(** Expand up to 64 UTF-16 positions in request order, from the token to
    enclosing syntax and the whole document. Unparsed revisions retain token
    ranges. Limit each chain to 64 ranges and the shared traversal to 262,144
    syntax visits. Exhaustion raises a request error. *)
