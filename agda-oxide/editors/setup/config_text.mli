(** Edits of user configuration files that change only what [ag2o editor setup]
    owns. Every edit preserves the other bytes of the file, including comments,
    so a user's configuration is never rewritten wholesale. *)

type error = string
(** Why a file cannot be edited safely, for a message that names the file. *)

(** {1 Managed blocks}

    A managed block is a run of lines between two marker comments, for files
    with line comments: Lua, Vim script, Emacs Lisp and TOML. *)

val set_block :
  comment:string -> body:string -> string -> (string, error) result
(** Replace the block's body, or append a block after a blank line. [comment] is
    the line comment prefix, such as [--]. A begin marker without its end, or a
    second block, is an error. *)

val remove_block : comment:string -> string -> (string, error) result
(** Remove the block and the blank line that [set_block] added before it. A file
    without a block is returned unchanged. *)

val block : comment:string -> string -> (string option, error) result
(** The body of the block, if the file has one. *)

(** {1 JSON with comments}

    VS Code and Zed settings are JSON with comments and trailing commas. A
    member is named by its path of keys from the top-level object. Keys are
    compared by their spelling between the quotes. *)

val json_member : string -> path:string list -> (string option, error) result
(** The source text of the member's value. *)

val set_json_member :
  string -> path:string list -> value:string -> (string, error) result
(** Replace the value's text, or insert the member, creating the missing objects
    on its path. [value] is rendered JSON. An empty or blank file is an empty
    object. A value on the path that is not an object is an error. *)

val remove_json_member : string -> path:string list -> (string, error) result
(** Remove the member and its separating comma. A missing member leaves the text
    unchanged. *)
