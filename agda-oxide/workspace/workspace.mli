type t
type document

val create :
  ?max_documents:int ->
  ?max_uris:int ->
  ?max_source_bytes:int ->
  ?max_total_bytes:int ->
  ?max_steps:int ->
  ?hash_seed:int ->
  ?import_limits:Check.editor_limits ->
  unit ->
  t
(** Single-owner session. Defaults: 128 open documents, 4096 lifetime URI
    identities, 16 MiB per source, 64 MiB current source bytes, and 1M checking
    steps for each module's own check in a check or proof query. Query caches
    have additional bounded overhead. Checked imports kept between edits use
    [import_limits], by default [Check.default_editor_limits]. *)

val default_max_steps : int
(** The checking step budget of a workspace created without [~max_steps]:
    1_000_000. The playground's worker checks with it, so the native check of
    the playground examples passes the same budget. *)

val max_steps : t -> int
(** The checking step budget of each module's own check, the document and each
    of its imports alike, in a check or proof query. *)

val imports : t -> Check.editor_imports
(** The checked imports that every document check of this workspace reuses
    between edits, including the file checks of a language server. *)

(** {1 Document lifecycle}

    Versions strictly increase while open. Failed changes preserve the previous
    version and source. Reopening creates a fresh query graph. Closed URI
    identities remain bounded by [max_uris]; unknown lookups never insert.
    Changing or closing a closed document raises [Closed_document]. *)

val open_document : t -> uri:string -> version:int -> Source.t -> document
(** Raises [Already_open] when the URI names an open document. *)

val find : t -> uri:string -> document option
(** The open document for a URI. *)

val source_byte_limit : t -> document -> int
(** Maximum bytes for a replacement while the other documents stay open. *)

val change : t -> document -> version:int -> Source.t -> unit
(** Replace the source. Raises [Stale_version] unless the version increases. *)

val close : t -> document -> unit
(** Release the document's source bytes and open-document slot. Its URI identity
    stays interned. *)

(** {1 Document queries}

    Each query is computed on demand and reused until the source changes. Every
    reader except [uri] raises [Closed_document] after the document closes. *)

val uri : document -> string
val version : document -> int
val source : document -> Source.t
val tokens : document -> (Lex.t, Check.diagnostic) result
val syntax : document -> (Parse.t, Check.diagnostic) result
val check : document -> (Check.t, Check.diagnostic) result

val errors : document -> Check.diagnostic list
(** Every error of the current source, sorted by position, when it does not
    check: the first error of [check], and those that checking finds after
    blanking each failed top-level declaration. Empty when it checks. *)

val resolutions : document -> Check.navigation
(** What the check of the current source resolved, from the same query as
    [check]. *)

val navigation : document -> Navigation.t
(** What the names of the checked source refer to: those resolved before
    checking stopped, from the same query as [check]. The index is printed on
    the first request for a source and reused until the source changes. *)

val fmt : document -> (Fmt.edit list, Check.diagnostic) result
val lint : document -> (Lint.report, Check.diagnostic) result
val prove : document -> (Prove.t, Check.diagnostic) result
val positions : document -> Index.t

type statistics = { scans : int; parses : int; checks : int; proofs : int }

val statistics : document -> statistics
(** Execution counters used to verify cache reuse, independent of timing noise. *)

(** {1 Failures} *)

type resource =
  | Source_bytes
  | Total_bytes
  | Documents
  | Uri_identities
  | Uri_bytes

exception Resource_exhausted of resource
exception Already_open
exception Closed_document
exception Stale_version
