(** The editor's cursor, as the infoview bridge learns it from the messages the
    editor sends to the language server. A client that can send [ag2o/cursor]
    states it exactly; for other clients the position of the latest hover,
    highlight, definition, completion, signature or code action request, or the
    end of the latest edit, stands in for it. *)

type position = { line : int; character : int }
(** Zero-based LSP lines and UTF-16 columns. *)

type t = { uri : string; position : position }

type tracker
(** What the bridge knows: the latest cursor and whether the editor states it
    itself. *)

val create : unit -> tracker
val current : tracker -> t option

val observe : tracker -> Json.t -> bool
(** Learn from one message the editor sent. Once the editor has sent
    [ag2o/cursor], positions inferred from other messages are ignored. Returns
    whether the cursor changed. Malformed fields are ignored. *)

val to_json : t -> Json.t
(** [{ uri, position: { line, character } }], the params of [infoview/cursor]. *)

val end_of_insertion : position -> string -> position
(** Where the cursor lands after inserting the text at the position. *)
