(** Hover, go to definition, import links, highlights and builtin documents,
    answered from what the checker resolved in a document. A request position is
    a zero-based line and UTF-16 character; malformed positions raise
    [Wire.Request_error]. *)

type hover_format = Markdown | Plaintext

val hover :
  ?format:hover_format ->
  ?location:(Navigation.site -> Json.t option) @ local ->
  ?commands:bool ->
  Navigation.t ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** The name at the cursor in the negotiated format (default Markdown), or
    [null] when the cursor is on no resolved name. An editor cursor right after
    a name still names it. Markdown ends, after a rule, with the input keys of
    the name's characters, a link to its declaration through [location], and
    with [commands] the links [command:ag2o.revealDefinition] and
    [command:ag2o.showInfoview]. *)

val hover_info :
  ?location:(Navigation.site -> Json.t option) @ local ->
  Navigation.t ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** The [ag2o/hoverInfo] result: what a hover shows, as values: [range], [name],
    [kind], [signature] (a [Display]), [qualified], [module], [parent],
    [constructors] or [fields], [builtins], [documentation], [definition] and
    the [input] keys of the name's characters; [null] on no name. *)

val definition :
  ?file_uri:(string -> string option) @ local ->
  Workspace.t ->
  Navigation.t ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** The declaration of the name at the cursor. [file_uri] maps a normalized
    import path to the client's URI, defaulting to [Sync.file_uri]. The range
    comes from the snapshot the checker read, unless the client has the same
    bytes open. [null] when the name has no source declaration or no URI. *)

val location :
  file_uri:(string -> string option) @ local ->
  Workspace.t ->
  Workspace.document ->
  Navigation.site ->
  Json.t option
(** The LSP [Location] of a declaration site seen from a document: the document
    itself, an open document, a local file, or an embedded builtin module. The
    range comes from the snapshot the checker read, unless the client has the
    same bytes open. [None] when the site has no URI. *)

val import_target :
  file_uri:(string -> string option) @ local ->
  Check.navigation ->
  start:int ->
  length:int ->
  string option
(** The URI of a module resolved at exactly the given import name's byte span.
    Use the same builtin and file URI rules as definitions. *)

val document_highlight :
  Navigation.t -> Workspace.document -> (string * Json.t) list -> Json.t
(** Resolved occurrences in this document sharing the selected name's
    declaration site, in source order. A name without a declaration site returns
    [null]. At most 4096 ranges may be returned. *)

val virtual_document : (string * Json.t) list -> Json.t
(** The text of an embedded builtin module named by its [agx-builtin] URI. *)

module Highlight = Highlight
