(** Requests answered with text edits: whole-document and range formatting, and
    the quick fix that fills checked goals. Malformed parameters raise
    [Wire.Request_error]. *)

(** {1 Formatting} *)

val formatting_document :
  Workspace.document -> (string * Json.t) list -> Workspace.document
(** Validate the formatting options: a positive [tabSize] and a Boolean
    [insertSpaces]. The formatter has its own layout, so they only need to be
    well formed. *)

val formatting : Workspace.document -> Json.t
(** The formatter's edits of the whole document, at most 4096 of them. A
    rejected document fails with [-32803], an exhausted budget with [-32001]. *)

val range_formatting : Workspace.document -> (string * Json.t) list -> Json.t
(** The formatter's edits that lie entirely within the requested range. *)

(** {1 Editor ranges} *)

type selected_range = {
  first_line : int;
  first_column : int;
  last_line : int;
  last_column : int;
}
(** An editor range in zero-based lines and UTF-16 characters. *)

val selected_range : Json.t -> selected_range
(** Read a nonnegative, ordered editor range. *)

val selection_offsets :
  Workspace.document -> selected_range -> error:string -> int * int
(** Resolve both UTF-16 endpoints to byte offsets, clamping columns at line
    ends. Reject invalid lines and split surrogate pairs with [error]. *)

(** {1 Proof actions} *)

type code_actions =
  | Skip  (** The client asked for kinds other than quick fixes. *)
  | Quickfix of selected_range

val parse_code_actions : (string * Json.t) list -> code_actions

val wants_quickfix : Json.t -> bool
(** Whether a code action context admits quick fixes: it has a diagnostics
    array, and its [only] kinds, if any, include [""] or ["quickfix"]. *)

val touches : Workspace.document -> selected_range -> Lex.token -> bool
(** [touches document selection] resolves the UTF-16 endpoints once, clamping
    columns to line ends and rejecting invalid lines and split surrogate pairs.
    A cursor touches a token it is inside or at either end of. A nonempty
    selection touches a token it overlaps by at least one character. *)

val proof_actions :
  ?prove:(Workspace.document -> (Prove.t, Check.diagnostic) result) @ local ->
  Workspace.document ->
  code_actions ->
  Json.t
(** When the selection touches a goal that proof search solves, one quick fix
    that fills every solved goal of the checked document version, within 1 MiB
    of replacement text. Otherwise no actions. *)
