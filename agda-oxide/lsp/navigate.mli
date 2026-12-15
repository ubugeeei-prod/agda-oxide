(** Hover, go to definition, highlights, and the read-only builtin documents,
    answered from what the checker resolved in a document. A request position is
    a zero-based line and UTF-16 character; malformed positions raise
    [Wire.Request_error]. *)

val hover :
  Navigation.t -> Workspace.document -> (string * Json.t) list -> Json.t
(** Markdown for the name at the cursor, or [null] when the cursor is on no
    resolved name. An editor cursor right after a name still names it. *)

val definition :
  Workspace.t ->
  Navigation.t ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** The declaration of the name at the cursor: in the document itself, an open
    document, a local file, or an embedded builtin module. The range comes from
    the snapshot the checker read, unless the client has the same bytes open.
    [null] when the name has no source declaration or no URI. *)

val document_highlight :
  Navigation.t -> Workspace.document -> (string * Json.t) list -> Json.t
(** Resolved occurrences in this document sharing the selected name's
    declaration site, in source order. A name without a declaration site returns
    [null]. At most 4096 ranges may be returned. *)

val virtual_document : (string * Json.t) list -> Json.t
(** The text of an embedded builtin module named by its [agx-builtin] URI. *)

module Highlight = Highlight
