(** The modules a document's check reads, and the local file URIs that name
    documents.

    A check records every path its loader resolves, so that an edit or a disk
    change re-checks exactly the documents that read the changed path. *)

(** {1 Checking with recorded imports} *)

type files = {
  includes : string list @@ global;  (** Extra include directories. *)
  read : string -> limit:int -> (Source.t option, Check.import_error) result
  @@ global;
      (** Read a module file from disk within [limit] bytes; [None] when it is
          absent. *)
  libraries : Owning_library.files option @@ global;
      (** The reads that find the [.agda-lib] file owning each module, as
          [ag2o check] resolves it; [None] checks every module without a
          library, as [--no-libraries] does. *)
}

module Paths : Set.S with type elt = string

type dependencies =
  | Paths of Paths.t  (** The normalized paths the check looked up. *)
  | Exhausted
      (** The lookup budget ran out, so any change may affect the check. *)

val with_loader :
  files:files @ local ->
  overlay:(string -> Source.t option) ->
  path:string ->
  source_bytes:int ->
  Parse.t ->
  (library:Check.library ->
  load:Check.loader ->
  speculate:(unit -> Check.loader * (unit -> Check.loader)) ->
  Parse.t ->
  'a) ->
  'a * dependencies
(** Check [syntax] with a loader that prefers an open document's snapshot
    ([overlay]) over the file on disk. With [files.libraries], [library] is the
    library that owns the document, each loaded module carries the library that
    owns it, and the include directories of the document's library and of the
    libraries it depends on are searched before [files.includes], as
    {!Owning_library.resolve} gives them to [ag2o check]. The loader is bounded
    to 4096 lookups, 128 KiB of distinct path spellings, 16 MiB per module, and
    64 MiB of module text including the document's own [source_bytes].
    [speculate] returns the same loader and a rewind that restores these
    allowances and the recorded paths to their state when [speculate] was
    called. *)

val empty : dependencies
val is_empty : dependencies -> bool

val affected : dependencies -> Paths.t -> bool
(** Whether a change to the given paths can change the check: any recorded path
    changed, or the lookup was exhausted and anything changed. *)

(** {1 Document URIs} *)

val file_path : string -> string option
(** Percent-decode a [file:///] or [file://localhost/] URI of at most 8 KiB into
    a normalized absolute path. Queries, fragments, NUL bytes, invalid UTF-8,
    other schemes, and directory paths are refused. *)

val file_uri : string -> string option
(** The local file URI of an absolute file path, percent-encoding every byte
    other than unreserved characters and slashes, so that {!file_path} reads it
    back. *)
