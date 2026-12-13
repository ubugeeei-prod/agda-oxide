(** Owned feature cases under [.x/fixtures/owned/features/].

    Each case transcribes one feature of the Agda user manual's language
    reference. [parse] turns a case's path and bytes into a {!case} whose
    chapter, module name, expectation, and sibling imports are checked, so the
    upstream oracle, the agx parity test, and the feature matrix consume the
    same values. [classify] and {!record} describe what agx did with a case, and
    [matrix] renders the per-chapter totals. *)

val root : string
(** The include root of every case, relative to the repository root. *)

(** {1 Cases} *)

type chapter = private {
  number : int;  (** The position in the manual's reading order, from 1. *)
  name : string;
      (** The manual page name in [snake_case], such as [data_types]. *)
  word : string;
      (** The directory's spelling of [name]. Agda rejects a module name part
          that is a keyword, so [data], [record], [let], [mutual], [module],
          [syntax], [pattern], [abstract], [opaque], [with], and [instance] fuse
          with the next word: [datatypes]. *)
  title : string;  (** The manual page's title, such as [Data Types]. *)
}

val chapters : chapter list
(** Every chapter, in reading order. *)

val directory : chapter -> string
(** The chapter's directory below {!root}, such as [ch08_datatypes]. *)

val selects : string -> chapter -> bool
(** Whether a filter names the chapter by number ([ch08]), by directory
    ([ch08_datatypes] or [ch08_data_types]), or by page name ([datatypes] or
    [data_types]). *)

type expectation =
  | Accept  (** Pinned Agda accepts the module. *)
  | Reject of string
      (** Pinned Agda rejects the module, and its output contains this nonempty
          text. *)

type case = {
  chapter : chapter;
  path : string;
      (** The path below {!root}: [chNN_<chapter>/exNN_<case>.agda]. *)
  name : string;  (** The file's basename without [.agda]. *)
  module_name : string;  (** [chNN_<chapter>.exNN_<case>]. *)
  topic : string;
      (** The nonempty text after [<page>/] in the header, where [<page>] is the
          chapter's [name], [name] with hyphens, or [word]. *)
  expectation : expectation;
  notes : string list;
  description : string;
      (** The case's explanation in one line: its free comments in or right
          after the header, or else the first comment paragraph after the module
          line. Empty when there is none. *)
  imports : string list;
      (** Paths below {!root} of the sibling cases this module imports, in
          source order and without duplicates. *)
}

val parse : path:string -> string -> (case, string) result
(** Parse a case from its path below {!root} and its bytes.

    The file starts with an optional byte order mark, blank lines, and
    [{-# … #-}] pragma lines, followed by a block of [--] comment lines. In that
    block, a line [-- key: value] is a header field when its key is [feature],
    [expect], [agda-error], or [note], or a lowercase compound with a hyphen or
    an underscore; other comments are free text. [feature] and [expect] appear
    exactly once, [agda-error] exactly once when [expect] is [reject] and never
    otherwise, and [note] any number of times. A compound key that is not one of
    these, a field without a value, or [--key:] without a space is an error.
    After the block, blank lines and [--] comments may precede the line
    [module <module_name>]. An import of another chapter's case is an error; an
    import of a name that is not a case of this chapter is left to Agda. An
    error names the path and the first violated rule. *)

val dependencies : case list -> case -> (string list, string) result
(** The case's own path followed by every sibling it transitively imports, in
    sorted order. An imported sibling that is not in [cases] is left out, so
    Agda and agx report the missing module. *)

(** {1 agx outcomes} *)

type outcome =
  | Accepted
  | Rejected  (** An ordinary diagnostic. *)
  | Unsupported  (** A diagnostic that names unsupported input. *)
  | Exhausted  (** A resource limit stopped the check. *)

val classify : exit:int -> diagnostics:string -> outcome option
(** The outcome of [ag2o check] from its exit status and its first diagnostic
    line. Usage, I/O, and unknown statuses are infrastructure failures: [None]. *)

val sound : expectation -> outcome -> bool
(** False exactly when agx accepts a module that pinned Agda rejects. *)

val first_line : prefix:string -> string -> string
(** The first nonempty line of agx's diagnostics, normalized for a snapshot:
    [prefix] is removed wherever it occurs, metavariable numbers such as [_123]
    become [_], tabs become spaces, and the line is cut to 200 bytes without
    splitting a UTF-8 sequence. *)

type record = {
  case_name : string;
  expected : [ `Accept | `Reject ];
  outcome : outcome;
  diagnostic : string;  (** Empty for an accepted module. *)
}
(** One line of a chapter's outcome snapshot. *)

val render : record -> string
(** A tab-separated line, with its final newline. *)

val parse_records : string -> (record list, string) result
(** The records of a snapshot, one per line. *)

(** {1 Known wrong acceptances}

    A case that agx wrongly accepts while its fix is in progress is listed in
    [.x/fixtures/feature_known_wrong_acceptances.txt], one [<path>: <reason>]
    line per case, with [path] below {!root} and a reason that names the
    tracking fix. Blank lines and lines starting with [#] are ignored. *)

type known = { known_path : string; reason : string }

val parse_known : string -> (known list, string) result
(** The entries in file order. A malformed path, a missing reason, or a
    duplicate entry is an error. *)

val check_known : known list -> case list -> (unit, string) result
(** Every entry names one of the cases, and that case expects reject. *)

val parity : chapter -> known list -> record list -> string list
(** The parity problems of a chapter's records: an unlisted wrong acceptance, a
    listed case that agx no longer accepts, and a listed case of this chapter
    without a record. Empty when the gate passes. *)

val update_readme :
  known:known list ->
  (chapter * case list * record list) list ->
  string ->
  (string, string) result
(** Replace the single marked feature summary in the root README. *)

val matrix :
  known:known list -> (chapter * case list * record list) list -> string
(** The Markdown table of [.x/fixtures/owned/features/README.md]: for each
    chapter, its cases, pinned Agda's expectations, and agx's recorded outcomes,
    followed by the totals. agx is wrong when it rejects with an ordinary
    diagnostic a case that Agda accepts, or accepts a case that Agda rejects. A
    case without a record is counted as not recorded. *)

val chapter_readme :
  known:known list -> chapter -> case list -> record list -> string
(** The README of a chapter directory: its title, a link to the manual page, and
    a numbered list with one line per case, giving the case's topic,
    explanation, pinned Agda's expectation, and agx's recorded outcome. *)
